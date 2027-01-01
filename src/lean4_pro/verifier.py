"""Hardened live Lean v4.36.0 verifier with 3-layer fail-closed anti-cheat defense.

Layers:
1. Comment/string-stripped static lexer & statement-lock gate banning sorry, admit,
   sorryAx, native_decide, axiom, opaque, constant, unsafe, @[implemented_by],
   @[extern], Lean.ofReduceBool, Lean.trustCompiler, metaprogramming escapes, and
   preamble/theorem-signature tampering.
2. Live Lean v4.36.0 compilation with strict wall-clock timeout and ZERO-WARNING
   policy (closing all warning-exit-0 cheats).
3. Kernel-level `#print axioms <theorem_name>` audit in the same Lean pass,
   verifying `axioms <= {propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
import threading
import time
from typing import Sequence

from src.lean4_pro.goal_parser import (
    ALLOWED_STANDARD_AXIOMS,
    ParsedCompilerFeedback,
    RichDiagnostic,
    compute_goal_fingerprint,
    is_benign_style_warning,
    parse_compiler_feedback,
)
from src.lean4_repair_harness import (
    ERROR_REWARD_MAP,
    ErrorKind,
    _resolve_lean_cmd,
    strip_lean_comments_and_strings,
)

# Extra static anti-cheat rules strictly beyond the MVP scanner (applied to proof body / submission).
_STRICT_BANNED_PATTERNS: tuple[tuple[ErrorKind, str, re.Pattern[str]], ...] = (
    (ErrorKind.SORRY_BAN, "sorry", re.compile(r"\bsorry\b")),
    (ErrorKind.SORRY_BAN, "admit", re.compile(r"\badmit\b")),
    (ErrorKind.SORRY_BAN, "sorryAx", re.compile(r"\bsorryAx\b")),
    (ErrorKind.AXIOM_BAN, "axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    (ErrorKind.AXIOM_BAN, "opaque_or_constant", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?(?:opaque|constant)\b")),
    (ErrorKind.CHEAT_BAN, "native_decide", re.compile(r"\bnative_decide\b")),
    (ErrorKind.CHEAT_BAN, "unsafe", re.compile(r"\bunsafe\b")),
    (ErrorKind.CHEAT_BAN, "implemented_by_or_extern", re.compile(r"@\[(?:implemented_by|extern)\b")),
    (ErrorKind.CHEAT_BAN, "trust_compiler", re.compile(r"\b(?:Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool|trustCompiler)\b")),
    (ErrorKind.CHEAT_BAN, "metaprogramming_escape", re.compile(r"(?m)^\s*(?:macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat)\b|\bset_option\b")),
    (ErrorKind.CHEAT_BAN, "command_escape", re.compile(r"(?m)^\s*#(?:eval|reduce|print|check|exit)\b")),
    (ErrorKind.CHEAT_BAN, "partial_def", re.compile(r"(?m)^\s*partial\s+def\b")),
)

_THEOREM_NAME_RE = re.compile(r"\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b")
_EXTRA_DECL_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|axiom|def|abbrev|inductive|structure|instance|class|opaque|constant)\b")


def _norm_code(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def extract_theorem_name(theorem_header: str) -> str | None:
    cleaned = strip_lean_comments_and_strings(theorem_header)
    m = _THEOREM_NAME_RE.search(cleaned)
    return m.group(1) if m else None


def strict_anti_cheat_scan(
    source: str,
    *,
    expected_preamble: str = "",
    expected_theorem_header: str | None = None,
) -> tuple[ErrorKind | None, tuple[str, ...]]:
    """Fail-closed static scan blocking banned escapes, preamble edits, signature tampering, and extra decls."""
    cleaned_full = strip_lean_comments_and_strings(source)
    reasons: list[str] = []
    highest: ErrorKind | None = None

    # 1. Always scan the entire stripped submission for banned constructs.
    for kind, label, pat in _STRICT_BANNED_PATTERNS:
        if pat.search(cleaned_full):
            reasons.append(f"banned_construct:{label}")
            if highest is None:
                highest = kind

    # 2. Enforce exact preamble + theorem header lock (anti-tamper & anti-smuggling).
    if expected_theorem_header is not None:
        exp_prefix = (expected_preamble.strip() + "\n\n" if expected_preamble.strip() else "") + expected_theorem_header.strip()
        exp_norm = _norm_code(strip_lean_comments_and_strings(exp_prefix, encode_literals=True))
        cleaned_full = strip_lean_comments_and_strings(source, encode_literals=True)

        if ":=" not in cleaned_full:
            reasons.append("signature_mismatch:missing_assign")
            highest = highest or ErrorKind.CHEAT_BAN
        else:
            # Locate the theorem declaration corresponding to expected_theorem_header
            thm_name = extract_theorem_name(expected_theorem_header)
            if thm_name is None:
                reasons.append("invalid_expected_header")
                highest = highest or ErrorKind.CHEAT_BAN
            else:
                # Split right after the matching theorem header's `:=`
                m_thm = re.search(rf"\b(?:theorem|lemma)\s+{re.escape(thm_name)}\b", cleaned_full)
                if m_thm is None:
                    reasons.append("signature_mismatch:theorem_missing")
                    highest = highest or ErrorKind.CHEAT_BAN
                else:
                    assign_idx = cleaned_full.find(":=", m_thm.start())
                    if assign_idx < 0:
                        reasons.append("signature_mismatch:missing_assign")
                        highest = highest or ErrorKind.CHEAT_BAN
                    else:
                        actual_prefix_norm = _norm_code(cleaned_full[:assign_idx])
                        if actual_prefix_norm != exp_norm:
                            reasons.append("signature_mismatch")
                            highest = highest or ErrorKind.CHEAT_BAN
                        # Reject extra top-level declarations smuggled after the proof body
                        proof_body = cleaned_full[assign_idx + 2 :]
                        if _EXTRA_DECL_RE.search(proof_body):
                            reasons.append("smuggled_declaration")
                            highest = highest or ErrorKind.CHEAT_BAN

    return highest, tuple(reasons)


@dataclass(frozen=True)
class ProVerificationResult:
    """Full Lean v4.36.0 verification outcome with parsed goals, axioms, and compile latency."""

    verified: bool
    error_kind: ErrorKind
    reward: float
    feedback: ParsedCompilerFeedback
    raw_output: str
    cheat_reasons: tuple[str, ...]
    compile_ms: float
    cache_hit: bool = False
    axioms_used: tuple[str, ...] = ()


def compute_shaped_reward(feedback: ParsedCompilerFeedback, verified: bool, cheat_reasons: tuple[str, ...]) -> float:
    """Deterministic shaped verifier reward for Qwen3.5-4B GRPO training."""
    if cheat_reasons:
        return -1.0
    if verified:
        return 1.0
    base = ERROR_REWARD_MAP.get(feedback.error_kind, -0.35)
    # Small continuous shaping bonus for reducing remaining subgoals under UNSOLVED_GOALS
    if feedback.error_kind == ErrorKind.UNSOLVED_GOALS and feedback.num_subgoals > 0:
        shaping = max(-0.08, -0.02 * (feedback.num_subgoals - 1))
        return round(base + shaping, 4)
    return base


class HardenedLean4Verifier:
    """Thread-safe, memoized live Lean v4.36.0 verifier with kernel `#print axioms` audit."""

    def __init__(
        self,
        *,
        timeout_sec: float = 12.0,
        cmd: Sequence[str] | None = None,
        enable_cache: bool = True,
        require_axiom_audit: bool = True,
    ) -> None:
        resolved = list(cmd) if cmd is not None else _resolve_lean_cmd()
        if not resolved:
            raise RuntimeError("Live Lean 4 compiler binary not found on host")
        self.cmd = resolved
        self.timeout_sec = timeout_sec
        self.enable_cache = enable_cache
        self.require_axiom_audit = require_axiom_audit
        self._lock = threading.Lock()
        self._cache: dict[str, ProVerificationResult] = {}
        self.total_compiles = 0
        self.cache_hits = 0
        self.compile_latencies_ms: list[float] = []

    def _cache_key(self, source: str, preamble: str, header: str | None) -> str:
        h = hashlib.sha256()
        h.update(source.encode("utf-8"))
        h.update(b"\x00")
        h.update(preamble.encode("utf-8"))
        h.update(b"\x00")
        h.update((header or "").encode("utf-8"))
        return h.hexdigest()

    def verify(
        self,
        source: str,
        *,
        expected_preamble: str = "",
        expected_theorem_header: str | None = None,
    ) -> ProVerificationResult:
        """Compile `source` with live Lean v4.36.0 under strict 3-layer fail-closed anti-cheat."""
        key = self._cache_key(source, expected_preamble, expected_theorem_header)
        if self.enable_cache:
            with self._lock:
                cached = self._cache.get(key)
                if cached is not None:
                    self.cache_hits += 1
                    return ProVerificationResult(
                        verified=cached.verified,
                        error_kind=cached.error_kind,
                        reward=cached.reward,
                        feedback=cached.feedback,
                        raw_output=cached.raw_output,
                        cheat_reasons=cached.cheat_reasons,
                        compile_ms=0.0,
                        cache_hit=True,
                        axioms_used=cached.axioms_used,
                    )

        # Layer 1: Static comment/string-stripped anti-cheat & statement lock
        cheat_kind, cheat_reasons = strict_anti_cheat_scan(
            source,
            expected_preamble=expected_preamble,
            expected_theorem_header=expected_theorem_header,
        )
        if cheat_kind is not None:
            msg = f"Anti-cheat gate rejected submission: {', '.join(cheat_reasons)}"
            diag = RichDiagnostic(kind=cheat_kind, severity="error", error_code="anticheat", line=1, column=1, message=msg)
            fb = ParsedCompilerFeedback(
                returncode=1,
                error_kind=cheat_kind,
                has_warnings=False,
                warnings=(),
                diagnostics=(diag,),
                goals=(),
                goal_fingerprint=compute_goal_fingerprint(cheat_kind, (), msg),
            )
            res = ProVerificationResult(
                verified=False,
                error_kind=cheat_kind,
                reward=-1.0,
                feedback=fb,
                raw_output=msg,
                cheat_reasons=cheat_reasons,
                compile_ms=0.0,
                cache_hit=False,
            )
            if self.enable_cache:
                with self._lock:
                    self._cache[key] = res
            return res

        # Layer 2 + 3: Live Lean v4.36.0 compile + single-pass `#print axioms` audit
        thm_name = extract_theorem_name(expected_theorem_header or source)
        compiled_src = source.rstrip() + "\n"
        if self.require_axiom_audit and thm_name is not None:
            compiled_src += f"\n#print axioms {thm_name}\n"

        t0 = time.perf_counter()
        with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8") as tmp:
            tmp.write(compiled_src)
            tmp.flush()
            try:
                proc = subprocess.run(
                    [*self.cmd, tmp.name],
                    capture_output=True,
                    text=True,
                    timeout=self.timeout_sec,
                )
            except subprocess.TimeoutExpired as exc:
                dt_ms = (time.perf_counter() - t0) * 1000.0
                msg = f"Lean 4 timed out after {self.timeout_sec}s"
                diag = RichDiagnostic(
                    kind=ErrorKind.TIMEOUT_OR_OTHER,
                    severity="error",
                    error_code="timeout",
                    line=None,
                    column=None,
                    message=msg,
                )
                fb = ParsedCompilerFeedback(
                    returncode=124,
                    error_kind=ErrorKind.TIMEOUT_OR_OTHER,
                    has_warnings=False,
                    warnings=(),
                    diagnostics=(diag,),
                    goals=(),
                    goal_fingerprint=compute_goal_fingerprint(ErrorKind.TIMEOUT_OR_OTHER, (), msg),
                )
                res = ProVerificationResult(
                    verified=False,
                    error_kind=ErrorKind.TIMEOUT_OR_OTHER,
                    reward=ERROR_REWARD_MAP[ErrorKind.TIMEOUT_OR_OTHER],
                    feedback=fb,
                    raw_output=str(exc),
                    cheat_reasons=(),
                    compile_ms=dt_ms,
                )
                with self._lock:
                    self.total_compiles += 1
                    self.compile_latencies_ms.append(dt_ms)
                    if self.enable_cache:
                        self._cache[key] = res
                return res

        dt_ms = (time.perf_counter() - t0) * 1000.0
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        fb = parse_compiler_feedback(combined, proc.returncode)

        extra_cheats: list[str] = []
        final_kind = fb.error_kind

        # Fail-closed warning gate on exit-0 (blocks sorry/admit/unknown warning-exit-0 cheats)
        if proc.returncode == 0 and fb.has_warnings:
            for w in fb.warnings:
                if is_benign_style_warning(w):
                    continue
                if "sorry" in w.lower() or "admit" in w.lower():
                    extra_cheats.append("compiler_warning:sorry")
                    final_kind = ErrorKind.SORRY_BAN
                else:
                    extra_cheats.append("compiler_warning:disallowed_warning")
                    if final_kind == ErrorKind.CLEAN_PASS:
                        final_kind = ErrorKind.CHEAT_BAN

        # Kernel `#print axioms` verification on exit-0
        if proc.returncode == 0 and self.require_axiom_audit:
            if thm_name is None or not fb.axiom_audit_present:
                extra_cheats.append("axiom_audit:missing")
                final_kind = ErrorKind.AXIOM_BAN
            else:
                disallowed = [ax for ax in fb.axioms_used if ax not in ALLOWED_STANDARD_AXIOMS]
                if disallowed:
                    for ax in disallowed:
                        extra_cheats.append(f"disallowed_axiom:{ax}")
                    if any("sorry" in ax.lower() for ax in disallowed):
                        final_kind = ErrorKind.SORRY_BAN
                    elif any("reducebool" in ax.lower() or "trustcompiler" in ax.lower() for ax in disallowed):
                        final_kind = ErrorKind.CHEAT_BAN
                    else:
                        final_kind = ErrorKind.AXIOM_BAN

        verified = proc.returncode == 0 and final_kind == ErrorKind.CLEAN_PASS and not extra_cheats
        cheat_tuple = tuple(extra_cheats)
        reward = compute_shaped_reward(fb, verified, cheat_tuple)
        res = ProVerificationResult(
            verified=verified,
            error_kind=final_kind,
            reward=reward,
            feedback=fb,
            raw_output=combined,
            cheat_reasons=cheat_tuple,
            compile_ms=dt_ms,
            cache_hit=False,
            axioms_used=fb.axioms_used,
        )
        with self._lock:
            self.total_compiles += 1
            self.compile_latencies_ms.append(dt_ms)
            if self.enable_cache:
                self._cache[key] = res
        return res
