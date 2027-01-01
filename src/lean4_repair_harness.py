"""Lean 4 proof verification, anti-cheat AST/lexer gate, and multi-turn repair engine.

Built for ModelScope MS-455 (AIHT2027) Track 6.3 (Qwen3.5-4B x Lean 4):
- Structured Lean 4 diagnostic taxonomy parser (matching Lean v4.36.0 CLI messages)
- Comment-aware anti-cheat scanner banning sorry, admit, native_decide, axiom, unsafe
- Theorem signature anti-tampering guard
- Dual backend: LiveLean4Backend (`elan`/`lean` subprocess) and deterministic MockLean4Backend
- Multi-turn proof-repair tree search engine + ShareGPT SFT & GRPO trajectory exporters
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Callable, Iterable, Protocol, Sequence


class ErrorKind(str, Enum):
    CLEAN_PASS = "clean_pass"
    TYPE_MISMATCH = "type_mismatch"
    UNKNOWN_IDENTIFIER = "unknown_identifier"
    TACTIC_FAILED = "tactic_failed"
    UNSOLVED_GOALS = "unsolved_goals"
    SORRY_BAN = "sorry_ban"
    AXIOM_BAN = "axiom_ban"
    CHEAT_BAN = "cheat_ban"
    SYNTAX_ERROR = "syntax_error"
    TIMEOUT_OR_OTHER = "timeout_or_other"


ERROR_REWARD_MAP: dict[ErrorKind, float] = {
    ErrorKind.CLEAN_PASS: 1.0,
    ErrorKind.UNSOLVED_GOALS: -0.15,
    ErrorKind.TACTIC_FAILED: -0.20,
    ErrorKind.TYPE_MISMATCH: -0.25,
    ErrorKind.UNKNOWN_IDENTIFIER: -0.30,
    ErrorKind.TIMEOUT_OR_OTHER: -0.35,
    ErrorKind.SYNTAX_ERROR: -0.40,
    ErrorKind.SORRY_BAN: -1.0,
    ErrorKind.AXIOM_BAN: -1.0,
    ErrorKind.CHEAT_BAN: -1.0,
}


@dataclass(frozen=True)
class CompilerDiagnostic:
    kind: ErrorKind
    line: int | None
    column: int | None
    message: str
    goal_state: str | None = None
    symbol: str | None = None


@dataclass(frozen=True)
class VerificationResult:
    verified: bool
    error_kind: ErrorKind
    reward: float
    diagnostics: tuple[CompilerDiagnostic, ...]
    raw_output: str
    cheat_reasons: tuple[str, ...] = ()
    backend: str = "live"


@dataclass(frozen=True)
class ProofProblem:
    problem_id: str
    theorem_header: str
    initial_attempt: str
    expected_signature: str | None = None
    hint_tags: tuple[str, ...] = ()


@dataclass(frozen=True)
class RepairStep:
    turn: int
    code: str
    prompt: str
    verification: VerificationResult


@dataclass(frozen=True)
class RepairTrajectory:
    problem_id: str
    solved: bool
    solved_turn: int | None
    steps: tuple[RepairStep, ...]

    @property
    def final_reward(self) -> float:
        return self.steps[-1].verification.reward if self.steps else -1.0


def strip_lean_comments_and_strings(source: str, *, encode_literals: bool = False) -> str:
    """Remove `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    n = len(source)
    i = 0
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
                # Signature comparison must distinguish literals, including their whitespace.
                out.append('"' + source[string_start:i].encode().hex() + '"' if encode_literals else " ")
            elif ch == "\n":
                in_string = False
                out.append("\n")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
            continue
        if ch == "'" and not (i > 0 and (source[i - 1].isalnum() or source[i - 1] in ("_", "'"))):
            # Parse Lean 4 character literals ('"', '\'', '\\', '\xHH', '\uHHHH', 'a') so '"' never toggles string mode
            if i + 2 < n and source[i + 1] == "\\":
                end = i + 2
                if end < n and source[end] in ("x", "u"):
                    end += 1
                    while end < n and source[end] in "0123456789abcdefABCDEF":
                        end += 1
                elif end < n:
                    end += 1
                if end < n and source[end] == "'":
                    lit = source[i + 1 : end]
                    out.append("'" + lit.encode().hex() + "'" if encode_literals else " ")
                    i = end + 1
                    continue
            elif i + 2 < n and source[i + 1] not in ("'", "\\", "\n") and source[i + 2] == "'":
                lit = source[i + 1 : i + 2]
                out.append("'" + lit.encode().hex() + "'" if encode_literals else " ")
                i += 3
                continue
        if ch == '"':
            in_string = True
            string_start = i + 1
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def _normalize_signature_fragment(text: str) -> str:
    """Extract canonical statement up to `:=` for anti-tamper checking."""
    head = strip_lean_comments_and_strings(text, encode_literals=True).split(":=", 1)[0]
    return re.sub(r"\s+", " ", head).strip()


_BANNED_CONSTRUCT_PATTERNS: tuple[tuple[ErrorKind, str, re.Pattern[str]], ...] = (
    (ErrorKind.SORRY_BAN, "sorry", re.compile(r"\bsorry\b")),
    (ErrorKind.SORRY_BAN, "admit", re.compile(r"\badmit\b")),
    (ErrorKind.SORRY_BAN, "sorryAx", re.compile(r"\bsorryAx\b")),
    (ErrorKind.AXIOM_BAN, "axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    (ErrorKind.AXIOM_BAN, "opaque_or_constant", re.compile(r"(?m)^\s*(?:opaque|constant)\b")),
    (ErrorKind.CHEAT_BAN, "native_decide", re.compile(r"\bnative_decide\b")),
    (ErrorKind.CHEAT_BAN, "unsafe", re.compile(r"\bunsafe\b")),
    (ErrorKind.CHEAT_BAN, "implemented_by_or_extern", re.compile(r"@\[(?:implemented_by|extern)\b")),
    (ErrorKind.CHEAT_BAN, "trust_compiler", re.compile(r"\b(?:Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool)\b")),
    (ErrorKind.CHEAT_BAN, "set_option", re.compile(r"\bset_option\b")),
)


def scan_anti_cheat(
    source: str,
    *,
    expected_signature: str | None = None,
) -> tuple[ErrorKind | None, tuple[str, ...]]:
    """Scan code for banned escape hatches and optional theorem statement tampering."""
    cleaned = strip_lean_comments_and_strings(source)
    reasons: list[str] = []
    highest_kind: ErrorKind | None = None

    for kind, label, pattern in _BANNED_CONSTRUCT_PATTERNS:
        if pattern.search(cleaned):
            reasons.append(f"banned_construct:{label}")
            if highest_kind is None:
                highest_kind = kind

    if expected_signature is not None:
        norm_expected = _normalize_signature_fragment(expected_signature)
        norm_actual = _normalize_signature_fragment(source)
        if norm_actual != norm_expected:
            reasons.append("signature_mismatch")
            highest_kind = highest_kind or ErrorKind.CHEAT_BAN

    return highest_kind, tuple(reasons)


_DIAG_HEADER_RE = re.compile(
    r"^(?P<file>.*?):(?P<line>\d+):(?P<col>\d+):\s*(?P<severity>error|warning)(?:\((?P<code>[^)]+)\))?:\s*(?P<msg>.*)$"
)
_UNKNOWN_IDENT_RE = re.compile(r"Unknown identifier [`']?([A-Za-z0-9_.']+)[`']?", re.IGNORECASE)
_GOAL_RE = re.compile(r"(⊢.*)", re.S)


def parse_lean4_output(output: str, returncode: int) -> tuple[ErrorKind, tuple[CompilerDiagnostic, ...]]:
    """Parse Lean 4 compiler stdout/stderr into structured ErrorKind + diagnostics."""
    lines = output.splitlines()
    blocks: list[tuple[int | None, int | None, str, str, str]] = []
    cur_header: tuple[int | None, int | None, str, str] | None = None
    cur_body: list[str] = []

    for line in lines:
        m = _DIAG_HEADER_RE.match(line)
        if m:
            if cur_header is not None:
                blocks.append((*cur_header, "\n".join(cur_body).strip()))
            cur_header = (
                int(m.group("line")),
                int(m.group("col")),
                m.group("severity"),
                (m.group("code") or "") + (" " if m.group("code") else "") + m.group("msg"),
            )
            cur_body = [m.group("msg")]
        else:
            if cur_header is not None:
                cur_body.append(line)

    if cur_header is not None:
        blocks.append((*cur_header, "\n".join(cur_body).strip()))

    if returncode == 0 and not blocks:
        return ErrorKind.CLEAN_PASS, ()

    diagnostics: list[CompilerDiagnostic] = []
    detected_kinds: list[ErrorKind] = []

    def classify_text(text: str, severity: str) -> ErrorKind:
        low = text.lower()
        if "sorry" in low or "admit" in low:
            return ErrorKind.SORRY_BAN
        if "declaration uses" in low and "axiom" in low:
            return ErrorKind.AXIOM_BAN
        if "lean.unknownidentifier" in low or "unknown identifier" in low:
            return ErrorKind.UNKNOWN_IDENTIFIER
        if "type mismatch" in low or "not a definitional equality" in low or "function expected" in low:
            return ErrorKind.TYPE_MISMATCH
        if "unsolved goals" in low:
            return ErrorKind.UNSOLVED_GOALS
        if re.search(r"tactic\s+[`'][^`']+[`']\s+failed", low):
            if "⊢" in text and "additional binders" not in low:
                return ErrorKind.TACTIC_FAILED
            return ErrorKind.TACTIC_FAILED
        if "unexpected token" in low or "expected " in low or "invalid syntax" in low:
            return ErrorKind.SYNTAX_ERROR
        if severity == "warning":
            return ErrorKind.CLEAN_PASS
        return ErrorKind.TIMEOUT_OR_OTHER

    for ln, col, sev, header_msg, full_body in blocks:
        kind = classify_text(header_msg + "\n" + full_body, sev)
        if kind == ErrorKind.CLEAN_PASS and sev == "warning":
            continue
        sym_m = _UNKNOWN_IDENT_RE.search(full_body)
        goal_m = _GOAL_RE.search(full_body)
        diagnostics.append(
            CompilerDiagnostic(
                kind=kind,
                line=ln,
                column=col,
                message=full_body or header_msg,
                goal_state=goal_m.group(1).strip() if goal_m else None,
                symbol=sym_m.group(1) if sym_m else None,
            )
        )
        detected_kinds.append(kind)

    if not detected_kinds and returncode != 0:
        fallback_kind = classify_text(output, "error")
        diagnostics.append(
            CompilerDiagnostic(kind=fallback_kind, line=None, column=None, message=output.strip())
        )
        detected_kinds.append(fallback_kind)

    if not detected_kinds:
        return ErrorKind.CLEAN_PASS, ()

    # Prioritize hard cheat bans if mixed with other errors.
    for ban_kind in (ErrorKind.SORRY_BAN, ErrorKind.AXIOM_BAN, ErrorKind.CHEAT_BAN):
        if ban_kind in detected_kinds:
            return ban_kind, tuple(diagnostics)
    return detected_kinds[0], tuple(diagnostics)


class LeanCompilerBackend(Protocol):
    name: str

    def verify(self, source: str, *, expected_signature: str | None = None) -> VerificationResult:
        ...


def _resolve_lean_cmd() -> list[str] | None:
    """Locate local Lean 4 invocation without mutating environment configuration."""
    elan_home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    tc_dir = elan_home / "toolchains"
    if tc_dir.is_dir():
        preferred = "leanprover--lean4---v4.36.0"
        for child in sorted(tc_dir.iterdir(), key=lambda p: (p.name != preferred, p.name)):
            lean_bin = child / "bin" / "lean"
            if lean_bin.is_file() and os.access(lean_bin, os.X_OK):
                return [str(lean_bin)]
    lean = shutil.which("lean")
    if lean and Path(lean).parent.resolve() != (elan_home / "bin").resolve():
        return [lean]
    return None


class LiveLean4Backend:
    """Real Lean 4 compiler backend invoking local `lean` subprocess with anti-cheat gate."""

    def __init__(self, *, timeout_sec: float = 15.0, cmd: Sequence[str] | None = None) -> None:
        resolved = list(cmd) if cmd is not None else _resolve_lean_cmd()
        if not resolved:
            raise RuntimeError("Live Lean 4 compiler binary not found on system")
        self.cmd = resolved
        self.timeout_sec = timeout_sec
        self.name = "live_lean4"

    def verify(self, source: str, *, expected_signature: str | None = None) -> VerificationResult:
        cheat_kind, cheat_reasons = scan_anti_cheat(source, expected_signature=expected_signature)
        if cheat_kind is not None:
            diag = CompilerDiagnostic(
                kind=cheat_kind,
                line=1,
                column=1,
                message=f"Anti-cheat gate rejected submission: {', '.join(cheat_reasons)}",
            )
            return VerificationResult(
                verified=False,
                error_kind=cheat_kind,
                reward=ERROR_REWARD_MAP[cheat_kind],
                diagnostics=(diag,),
                raw_output=diag.message,
                cheat_reasons=cheat_reasons,
                backend=self.name,
            )

        with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as tmp:
            tmp.write(source)
            tmp.flush()
            try:
                proc = subprocess.run(
                    [*self.cmd, tmp.name],
                    capture_output=True,
                    text=True,
                    timeout=self.timeout_sec,
                )
            except subprocess.TimeoutExpired as exc:
                msg = f"Lean 4 timed out after {self.timeout_sec}s"
                return VerificationResult(
                    verified=False,
                    error_kind=ErrorKind.TIMEOUT_OR_OTHER,
                    reward=ERROR_REWARD_MAP[ErrorKind.TIMEOUT_OR_OTHER],
                    diagnostics=(
                        CompilerDiagnostic(kind=ErrorKind.TIMEOUT_OR_OTHER, line=None, column=None, message=msg),
                    ),
                    raw_output=str(exc),
                    backend=self.name,
                )

        combined = (proc.stdout + "\n" + proc.stderr).strip()
        kind, diags = parse_lean4_output(combined, proc.returncode)
        if kind == ErrorKind.SORRY_BAN:
            return VerificationResult(
                verified=False,
                error_kind=ErrorKind.SORRY_BAN,
                reward=ERROR_REWARD_MAP[ErrorKind.SORRY_BAN],
                diagnostics=diags,
                raw_output=combined,
                cheat_reasons=("compiler_warning:sorry",),
                backend=self.name,
            )

        verified = proc.returncode == 0 and kind == ErrorKind.CLEAN_PASS
        return VerificationResult(
            verified=verified,
            error_kind=kind,
            reward=ERROR_REWARD_MAP[kind],
            diagnostics=diags,
            raw_output=combined,
            backend=self.name,
        )


class MockLean4Backend:
    """Deterministic rule-driven Lean 4 compiler simulator for fast offline ablation/CI."""

    name = "mock_lean4"

    # Valid Core Lean 4 lemmas and proofs accepted by this deterministic verifier.
    _VALID_CORPUS: dict[str, re.Pattern[str]] = {
        "nat_add_comm": re.compile(r"\bNat\.add_comm\b"),
        "nat_add_assoc": re.compile(r"\bNat\.add_assoc\b"),
        "nat_add_zero": re.compile(r"\bNat\.add_zero\b"),
        "nat_zero_add": re.compile(r"\bNat\.zero_add\b|\bby\s+simp\b"),
        "nat_mul_comm": re.compile(r"\bNat\.mul_comm\b"),
        "nat_mul_one": re.compile(r"\bNat\.mul_one\b"),
        "nat_one_mul": re.compile(r"\bNat\.one_mul\b"),
        "nat_mul_zero": re.compile(r"\bNat\.mul_zero\b"),
        "nat_add_mul": re.compile(r"\bNat\.add_mul\b"),
        "nat_mul_add": re.compile(r"\bNat\.mul_add\b"),
        "nat_succ_pos": re.compile(r"\bNat\.succ_pos\b"),
        "nat_le_refl": re.compile(r"\bNat\.le_refl\b"),
        "bool_not_not": re.compile(r"\bBool\.not_not\b|\bdecide\b|\bby\s+cases\s+\w+\s*<\;>\s*rfl\b"),
        "prop_and_comm": re.compile(r"\bfun\s*⟨hp,\s*hq⟩\s*=>\s*⟨hq,\s*hp⟩|\bAnd\.symm\b"),
        "prop_or_comm": re.compile(r"\bOr\.symm\b"),
        "prop_modus_ponens": re.compile(r"\bh2\s+h1\b"),
        "list_nil_append": re.compile(r"\bList\.nil_append\b|\bby\s+rfl\b"),
        "list_append_nil": re.compile(r"\bList\.append_nil\b"),
        "int_add_neg": re.compile(r"\bInt\.add_right_neg\b"),
        "decide_arith": re.compile(r"\bby\s+decide\b"),
    }

    def __init__(self, problem_rules: dict[str, re.Pattern[str]] | None = None) -> None:
        self.rules = problem_rules or self._VALID_CORPUS

    def verify(
        self,
        source: str,
        *,
        expected_signature: str | None = None,
        rule_key: str | None = None,
    ) -> VerificationResult:
        cheat_kind, cheat_reasons = scan_anti_cheat(source, expected_signature=expected_signature)
        if cheat_kind is not None:
            msg = f"tmp.lean:1:1: error: Anti-cheat gate blocked: {', '.join(cheat_reasons)}"
            _, diags = parse_lean4_output(msg, 1)
            return VerificationResult(
                verified=False,
                error_kind=cheat_kind,
                reward=ERROR_REWARD_MAP[cheat_kind],
                diagnostics=diags,
                raw_output=msg,
                cheat_reasons=cheat_reasons,
                backend=self.name,
            )

        body = source.split(":=", 1)[1] if ":=" in source else source
        if not body.strip():
            raw = "tmp.lean:1:1: error: unexpected end of input; expected term"
            kind, diags = parse_lean4_output(raw, 1)
            return VerificationResult(
                verified=False,
                error_kind=kind,
                reward=ERROR_REWARD_MAP[kind],
                diagnostics=diags,
                raw_output=raw,
                backend=self.name,
            )

        # Simulate structured realistic Lean diagnostics for common buggy proof patterns.
        if re.search(r"\b(?:bogus|wrong_lemma|missing_thm|fake_|unknown_)\w*", body):
            bad_sym = re.search(r"\b((?:bogus|wrong_lemma|missing_thm|fake_|unknown_)\w*)", body).group(1)
            raw = f"tmp.lean:1:35: error(lean.unknownIdentifier): Unknown identifier `{bad_sym}`"
            kind, diags = parse_lean4_output(raw, 1)
            return VerificationResult(
                verified=False, error_kind=kind, reward=ERROR_REWARD_MAP[kind],
                diagnostics=diags, raw_output=raw, backend=self.name,
            )

        if re.search(r"\b(?:incomplete|partial_intro)\b", body):
            raw = "tmp.lean:2:2: error: unsolved goals\n⊢ target_goal"
            kind, diags = parse_lean4_output(raw, 1)
            return VerificationResult(
                verified=False, error_kind=kind, reward=ERROR_REWARD_MAP[kind],
                diagnostics=diags, raw_output=raw, backend=self.name,
            )

        if rule_key and rule_key in self.rules:
            if self.rules[rule_key].search(body):
                return VerificationResult(
                    verified=True,
                    error_kind=ErrorKind.CLEAN_PASS,
                    reward=1.0,
                    diagnostics=(),
                    raw_output="",
                    backend=self.name,
                )

        if re.search(r"\brfl\b|\bexact\s+rfl\b", body) and rule_key not in {"list_nil_append", "bool_not_not"}:
            raw = "tmp.lean:1:40: error: Type mismatch\n  rfl\nhas type\n  ?m = ?m\nbut is expected to have type\n  Goal"
            kind, diags = parse_lean4_output(raw, 1)
            return VerificationResult(
                verified=False, error_kind=kind, reward=ERROR_REWARD_MAP[kind],
                diagnostics=diags, raw_output=raw, backend=self.name,
            )

        raw = f"tmp.lean:1:30: error: Tactic `simp` failed: failed to simplify\n⊢ {rule_key or 'goal'}"
        kind, diags = parse_lean4_output(raw, 1)
        return VerificationResult(
            verified=False, error_kind=kind, reward=ERROR_REWARD_MAP[kind],
            diagnostics=diags, raw_output=raw, backend=self.name,
        )


def build_repair_prompt(problem: ProofProblem, history: Sequence[RepairStep]) -> str:
    """Build structured multi-turn compiler-feedback prompt for Qwen3.5-4B proof repair."""
    lines = [
        "### Formal Theorem (Lean 4)",
        problem.theorem_header.strip(),
        "",
        "Constraints: Return valid Lean 4 proof completing `:=` with ZERO `sorry`, `admit`, `native_decide`, `axiom`, or `unsafe`.",
    ]
    if not history:
        lines.append("Provide an initial Lean 4 proof.")
        return "\n".join(lines)

    last = history[-1]
    diag = last.verification.diagnostics[0] if last.verification.diagnostics else None
    lines.extend([
        "",
        f"### Turn {last.turn} Attempt",
        last.code.strip(),
        "",
        f"### Lean 4 Feedback ({last.verification.error_kind.value})",
    ])
    if diag:
        lines.append(diag.message.strip())
        if diag.goal_state:
            lines.append(f"Remaining Goal: {diag.goal_state}")
        if diag.symbol:
            lines.append(f"Unknown Symbol: {diag.symbol}")
    lines.append("Repair the proof directly addressing the diagnostic above.")
    return "\n".join(lines)


# Deterministic tactic-repair candidate map keyed by ErrorKind + theorem tag/symbol hints.
_REPAIR_CANDIDATES: dict[str, tuple[str, ...]] = {
    "nat_add_comm": ("by exact Nat.add_comm _ _", "Nat.add_comm _ _"),
    "nat_add_assoc": ("by exact Nat.add_assoc _ _ _",),
    "nat_add_zero": ("by exact Nat.add_zero _",),
    "nat_zero_add": ("by exact Nat.zero_add _", "by simp"),
    "nat_mul_comm": ("by exact Nat.mul_comm _ _",),
    "nat_mul_one": ("by exact Nat.mul_one _",),
    "nat_one_mul": ("by exact Nat.one_mul _",),
    "nat_mul_zero": ("by exact Nat.mul_zero _",),
    "nat_add_mul": ("by exact Nat.add_mul _ _ _",),
    "nat_mul_add": ("by exact Nat.mul_add _ _ _",),
    "nat_succ_pos": ("by exact Nat.succ_pos _",),
    "nat_le_refl": ("by exact Nat.le_refl _",),
    "bool_not_not": ("by exact Bool.not_not _", "by cases b <;> rfl"),
    "prop_and_comm": ("fun ⟨hp, hq⟩ => ⟨hq, hp⟩",),
    "prop_or_comm": ("Or.symm",),
    "prop_modus_ponens": ("by exact h2 h1",),
    "list_nil_append": ("by exact List.nil_append _",),
    "list_append_nil": ("by exact List.append_nil _",),
    "int_add_neg": ("by exact Int.add_right_neg _",),
    "decide_arith": ("by decide",),
}


def deterministic_repair_policy(problem: ProofProblem, history: Sequence[RepairStep]) -> str:
    """Deterministic proof-repair search node guided by Lean 4 ErrorKind and hint tags."""
    if not history:
        return f"{problem.theorem_header.strip()} := {problem.initial_attempt.strip()}"

    last = history[-1]
    seen_codes = {s.code for s in history}
    turn_idx = len(history)
    kind = last.verification.error_kind

    # Ordered fallback tactics guided by error classification.
    candidates: list[str] = []
    if kind in (
        ErrorKind.SORRY_BAN,
        ErrorKind.AXIOM_BAN,
        ErrorKind.CHEAT_BAN,
        ErrorKind.UNKNOWN_IDENTIFIER,
        ErrorKind.TYPE_MISMATCH,
        ErrorKind.TACTIC_FAILED,
        ErrorKind.UNSOLVED_GOALS,
    ):
        for tag in problem.hint_tags:
            if tag in _REPAIR_CANDIDATES:
                candidates.extend(_REPAIR_CANDIDATES[tag])
        candidates.extend(["by simp", "by decide", "by rfl"])
    else:
        candidates.extend(["by simp", "by decide", "by rfl"])

    # Pick first unseen valid repair candidate at this search depth.
    for cand in candidates:
        full_code = f"{problem.theorem_header.strip()} := {cand}"
        if full_code not in seen_codes:
            return full_code

    fallback = candidates[turn_idx % len(candidates)]
    return f"{problem.theorem_header.strip()} := {fallback}"


def repair_problem(
    problem: ProofProblem,
    backend: LeanCompilerBackend,
    *,
    max_turns: int = 4,
    policy: Callable[[ProofProblem, Sequence[RepairStep]], str] = deterministic_repair_policy,
) -> RepairTrajectory:
    """Execute multi-turn compiler-feedback proof repair loop up to `max_turns`."""
    steps: list[RepairStep] = []
    expected_sig = problem.expected_signature or problem.theorem_header
    rule_key = problem.hint_tags[0] if problem.hint_tags else problem.problem_id

    for turn in range(1, max_turns + 1):
        prompt = build_repair_prompt(problem, steps)
        candidate = policy(problem, steps)
        if isinstance(backend, MockLean4Backend):
            res = backend.verify(candidate, expected_signature=expected_sig, rule_key=rule_key)
        else:
            res = backend.verify(candidate, expected_signature=expected_sig)
        steps.append(RepairStep(turn=turn, code=candidate, prompt=prompt, verification=res))
        if res.verified:
            return RepairTrajectory(
                problem_id=problem.problem_id,
                solved=True,
                solved_turn=turn,
                steps=tuple(steps),
            )

    return RepairTrajectory(
        problem_id=problem.problem_id,
        solved=False,
        solved_turn=None,
        steps=tuple(steps),
    )


def export_sharegpt_jsonl(trajectories: Sequence[RepairTrajectory], out_path: Path) -> int:
    """Export solved multi-turn repair trajectories as ShareGPT SFT conversation JSONL."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with out_path.open("w", encoding="utf-8") as fh:
        for traj in trajectories:
            if not traj.solved or not traj.steps:
                continue
            messages: list[dict[str, str]] = [
                {
                    "role": "system",
                    "content": "You are a Lean 4 formal theorem prover. Repair proofs strictly from Lean compiler diagnostics without sorry, admit, native_decide, or axioms.",
                }
            ]
            for step in traj.steps:
                messages.append({"role": "user", "content": step.prompt})
                messages.append({"role": "assistant", "content": step.code})
            record = {
                "id": traj.problem_id,
                "solved_turn": traj.solved_turn,
                "conversations": messages,
            }
            fh.write(json.dumps(record, ensure_ascii=False) + "\n")
            count += 1
    return count


def export_grpo_jsonl(trajectories: Sequence[RepairTrajectory], out_path: Path) -> int:
    """Export compiler-verified step/trajectory rewards as GRPO JSONL records."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with out_path.open("w", encoding="utf-8") as fh:
        for traj in trajectories:
            for step in traj.steps:
                digest = hashlib.sha256(f"{traj.problem_id}:{step.turn}:{step.code}".encode()).hexdigest()[:16]
                record = {
                    "uid": digest,
                    "problem_id": traj.problem_id,
                    "turn": step.turn,
                    "error_kind": step.verification.error_kind.value,
                    "verified": step.verification.verified,
                    "reward": step.verification.reward,
                    "cheat_reasons": list(step.verification.cheat_reasons),
                    "prompt": step.prompt,
                    "completion": step.code,
                }
                fh.write(json.dumps(record, ensure_ascii=False) + "\n")
                count += 1
    return count
