"""Lean v4.36.0 compiler diagnostic, goal-state, and kernel axiom output parser.

Parses multi-block Lean 4 CLI output into structured goal states (case names,
typed hypothesis contexts, target conclusions), exact line/column diagnostics,
error taxonomy, and `#print axioms` kernel audit results.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re

from src.lean4_repair_harness import ErrorKind

# Strict subset of standard Lean 4 kernel axioms permitted for verified theorems.
ALLOWED_STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_DIAG_HEADER_RE = re.compile(
    r"^(?P<file>.*?):(?P<line>\d+):(?P<col>\d+):\s*"
    r"(?P<severity>error|warning|info)(?:\((?P<code>[^)]+)\))?:\s*(?P<msg>.*)$"
)
_AXIOMS_LIST_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$")
_AXIOMS_NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")
_UNKNOWN_IDENT_RE = re.compile(r"Unknown identifier [`']?([A-Za-z0-9_.']+)[`']?", re.IGNORECASE)
_HYP_LINE_RE = re.compile(r"^(?P<names>[A-Za-z_][A-Za-z0-9_'.]*(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)*)\s*:\s*(?P<ty>.+)$")
_TYPE_MISMATCH_RE = re.compile(
    r"has type\s*\n\s*(?P<actual>.+?)\s*\nbut is expected to have type\s*\n\s*(?P<expected>.+?)(?:\n\n|\Z)",
    re.S,
)


@dataclass(frozen=True)
class Hypothesis:
    """Single typed hypothesis or local variable extracted from a Lean 4 goal context."""

    name: str
    type_expr: str


@dataclass(frozen=True)
class GoalBlock:
    """Single Lean 4 proof goal (`case ...`, local context hypotheses, and `⊢ target`)."""

    case_name: str | None
    hypotheses: tuple[Hypothesis, ...]
    target: str
    canonical_key: str


@dataclass(frozen=True)
class RichDiagnostic:
    """Structured Lean v4.36.0 compiler diagnostic with exact source location & goals."""

    kind: ErrorKind
    severity: str
    error_code: str | None
    line: int | None
    column: int | None
    message: str
    goals: tuple[GoalBlock, ...] = ()
    unknown_symbol: str | None = None
    actual_type: str | None = None
    expected_type: str | None = None


@dataclass(frozen=True)
class ParsedCompilerFeedback:
    """Complete structured representation of a Lean v4.36.0 compilation invocation."""

    returncode: int
    error_kind: ErrorKind
    has_warnings: bool
    warnings: tuple[str, ...]
    diagnostics: tuple[RichDiagnostic, ...]
    goals: tuple[GoalBlock, ...]
    goal_fingerprint: str
    axioms_used: tuple[str, ...] = ()
    axiom_audit_present: bool = False

    @property
    def primary_goal(self) -> GoalBlock | None:
        return self.goals[0] if self.goals else None

    @property
    def primary_diagnostic(self) -> RichDiagnostic | None:
        return self.diagnostics[0] if self.diagnostics else None

    @property
    def num_subgoals(self) -> int:
        return len(self.goals)


def _norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def _goal_canonical_key(case_name: str | None, hyps: tuple[Hypothesis, ...], target: str) -> str:
    parts = [f"case={case_name or ''}"]
    for h in hyps:
        parts.append(f"{h.name}:{_norm_ws(h.type_expr)}")
    parts.append(f"|- {_norm_ws(target)}")
    joined = "|".join(parts)
    return hashlib.sha256(joined.encode("utf-8")).hexdigest()[:16]


def parse_goal_blocks(text: str) -> tuple[GoalBlock, ...]:
    """Parse one or more Lean 4 tactic goal blocks (`case ...`, `h : T`, `⊢ G`) from diagnostic text."""
    lines = text.splitlines()
    blocks: list[GoalBlock] = []
    cur_case: str | None = None
    cur_hyps: list[tuple[list[str], list[str]]] = []
    in_goal_section = False
    i = 0
    n = len(lines)

    def flush_hyps() -> tuple[Hypothesis, ...]:
        out: list[Hypothesis] = []
        for names, ty_parts in cur_hyps:
            ty_str = _norm_ws(" ".join(ty_parts))
            for nm in names:
                out.append(Hypothesis(name=nm, type_expr=ty_str))
        return tuple(out)

    while i < n:
        raw = lines[i]
        stripped = raw.strip()
        if not stripped:
            # Blank line separates diagnostic prose from goal context or separates goal blocks.
            if not cur_hyps and cur_case is None:
                in_goal_section = True
            i += 1
            continue

        if stripped.startswith("case "):
            cur_case = stripped[len("case ") :].strip()
            cur_hyps = []
            in_goal_section = True
            i += 1
            continue

        if stripped.startswith("⊢"):
            target_parts = [stripped[1:].strip()]
            j = i + 1
            while j < n:
                nxt = lines[j]
                nxt_s = nxt.strip()
                if not nxt_s or nxt_s.startswith("case ") or nxt_s.startswith("⊢") or _HYP_LINE_RE.match(nxt_s):
                    break
                if nxt.startswith("  "):
                    target_parts.append(nxt_s)
                    j += 1
                else:
                    break
            target = _norm_ws(" ".join(target_parts))
            hyps_t = flush_hyps()
            blocks.append(
                GoalBlock(
                    case_name=cur_case,
                    hypotheses=hyps_t,
                    target=target,
                    canonical_key=_goal_canonical_key(cur_case, hyps_t, target),
                )
            )
            cur_case = None
            cur_hyps = []
            in_goal_section = True
            i = j
            continue

        # Detect hypothesis lines: either after blank line/case or matching `name : type`
        if in_goal_section or (not raw.startswith("  ") and ":" in stripped):
            # Avoid matching diagnostic prose lines such as `error: ...` or `Note: ...`
            hm = _HYP_LINE_RE.match(stripped)
            if hm and not stripped.lower().startswith(
                ("error:", "warning:", "note:", "hint:", "where", "the ", "a possible")
            ):
                names = hm.group("names").split()
                ty = hm.group("ty").strip()
                # Check if subsequent indented lines continue this hypothesis type
                ty_parts = [ty]
                j = i + 1
                while j < n and lines[j].startswith("  ") and not lines[j].strip().startswith("⊢"):
                    ty_parts.append(lines[j].strip())
                    j += 1
                cur_hyps.append((names, ty_parts))
                i = j
                continue

        i += 1

    return tuple(blocks)


def parse_axioms_output(output: str) -> tuple[bool, tuple[str, ...], str]:
    """Extract `#print axioms` audit lines and return `(found, axioms, cleaned_output)`."""
    found = False
    axioms: list[str] = []
    kept_lines: list[str] = []
    for line in output.splitlines():
        s = line.strip()
        m_none = _AXIOMS_NONE_RE.match(s)
        if m_none:
            found = True
            continue
        m_list = _AXIOMS_LIST_RE.match(s)
        if m_list:
            found = True
            raw_ax = m_list.group(2).strip()
            if raw_ax:
                for item in raw_ax.split(","):
                    tok = item.strip()
                    if tok and tok not in axioms:
                        axioms.append(tok)
            continue
        kept_lines.append(line)
    return found, tuple(axioms), "\n".join(kept_lines).strip()


def compute_goal_fingerprint(error_kind: ErrorKind, goals: tuple[GoalBlock, ...], fallback_msg: str = "") -> str:
    """Compute a deterministic canonical fingerprint for deduplicating proof search states."""
    if goals:
        keys = sorted(g.canonical_key for g in goals)
        payload = f"{error_kind.value}|" + "|".join(keys)
    else:
        payload = f"{error_kind.value}|{_norm_ws(fallback_msg)[:240]}"
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:20]


_BENIGN_LINTER_WARNING_RE = re.compile(
    r"(?:variable name [`'][^`']+[`'] is not explicitly referenced|this simp argument is unused|"
    r"unused variable|linter\.unused)",
    re.IGNORECASE,
)


def is_benign_style_warning(text: str) -> bool:
    """Return True only for pure style linters (unused variable/simp arg) that cannot weaken soundness."""
    low = text.lower()
    if any(tok in low for tok in ("sorry", "admit", "axiom", "unsafe", "native", "extern", "implemented_by")):
        return False
    return bool(_BENIGN_LINTER_WARNING_RE.search(text))


def _classify_diagnostic(text: str, severity: str, code: str | None) -> ErrorKind:
    low = (f"{code or ''} {text}").lower()
    if "sorry" in low or "admit" in low:
        return ErrorKind.SORRY_BAN
    if "declaration uses" in low and "axiom" in low:
        return ErrorKind.AXIOM_BAN
    if "lean.unknownidentifier" in low or "unknown identifier" in low or "unknown constant" in low:
        return ErrorKind.UNKNOWN_IDENTIFIER
    if "unsolved goals" in low:
        return ErrorKind.UNSOLVED_GOALS
    if "type mismatch" in low or "not a definitional equality" in low or "function expected" in low:
        return ErrorKind.TYPE_MISMATCH
    if (
        re.search(r"tactic\s+[`'][^`']+[`']\s+failed", low)
        or "omega could not prove" in low
        or "grind failed" in low
        or "failed to synthesize" in low
        or "no goals to be solved" in low
        or "did not find" in low
    ):
        return ErrorKind.TACTIC_FAILED
    if "unexpected token" in low or "unexpected end of input" in low or "expected " in low or "invalid syntax" in low:
        return ErrorKind.SYNTAX_ERROR
    if severity == "warning":
        if is_benign_style_warning(text):
            return ErrorKind.CLEAN_PASS
        return ErrorKind.CHEAT_BAN
    return ErrorKind.TIMEOUT_OR_OTHER


def parse_compiler_feedback(raw_output: str, returncode: int) -> ParsedCompilerFeedback:
    """Parse complete Lean v4.36.0 CLI output into structured diagnostics, goals, and axioms."""
    axiom_found, axioms_used, cleaned = parse_axioms_output(raw_output)
    lines = cleaned.splitlines()

    raw_blocks: list[tuple[int | None, int | None, str, str | None, str, str]] = []
    cur_hdr: tuple[int | None, int | None, str, str | None, str] | None = None
    cur_body: list[str] = []

    for line in lines:
        m = _DIAG_HEADER_RE.match(line)
        if m:
            if cur_hdr is not None:
                raw_blocks.append((*cur_hdr, "\n".join(cur_body).strip()))
            cur_hdr = (
                int(m.group("line")),
                int(m.group("col")),
                m.group("severity"),
                m.group("code"),
                m.group("msg"),
            )
            cur_body = [m.group("msg")]
        elif cur_hdr is not None:
            cur_body.append(line)

    if cur_hdr is not None:
        raw_blocks.append((*cur_hdr, "\n".join(cur_body).strip()))

    warnings: list[str] = []
    diagnostics: list[RichDiagnostic] = []
    all_goals: list[GoalBlock] = []
    error_kinds: list[ErrorKind] = []

    for ln, col, sev, code, hdr_msg, body in raw_blocks:
        if sev == "info":
            continue
        if sev == "warning":
            warnings.append(body or hdr_msg)
        kind = _classify_diagnostic(body or hdr_msg, sev, code)
        if sev == "warning" and kind == ErrorKind.CLEAN_PASS:
            continue
        goals = parse_goal_blocks(body)
        all_goals.extend(goals)

        sym_m = _UNKNOWN_IDENT_RE.search(body)
        tm_m = _TYPE_MISMATCH_RE.search(body)
        diagnostics.append(
            RichDiagnostic(
                kind=kind,
                severity=sev,
                error_code=code,
                line=ln,
                column=col,
                message=body or hdr_msg,
                goals=goals,
                unknown_symbol=sym_m.group(1) if sym_m else None,
                actual_type=_norm_ws(tm_m.group("actual")) if tm_m else None,
                expected_type=_norm_ws(tm_m.group("expected")) if tm_m else None,
            )
        )
        error_kinds.append(kind)

    if returncode != 0 and not diagnostics:
        kind = _classify_diagnostic(cleaned, "error", None)
        goals = parse_goal_blocks(cleaned)
        all_goals.extend(goals)
        diagnostics.append(
            RichDiagnostic(
                kind=kind,
                severity="error",
                error_code=None,
                line=None,
                column=None,
                message=cleaned or f"Lean exited with code {returncode}",
                goals=goals,
            )
        )
        error_kinds.append(kind)

    non_benign_warnings = [w for w in warnings if not is_benign_style_warning(w)]
    if returncode == 0 and not non_benign_warnings and not diagnostics:
        primary_kind = ErrorKind.CLEAN_PASS
    else:
        primary_kind = error_kinds[0] if error_kinds else ErrorKind.TIMEOUT_OR_OTHER
        # Prioritize hard cheat bans if mixed with other diagnostics.
        for ban in (ErrorKind.SORRY_BAN, ErrorKind.AXIOM_BAN, ErrorKind.CHEAT_BAN):
            if ban in error_kinds:
                primary_kind = ban
                break

    goal_tuple = tuple(all_goals)
    fallback_msg = diagnostics[0].message if diagnostics else cleaned
    fp = compute_goal_fingerprint(primary_kind, goal_tuple, fallback_msg)
    return ParsedCompilerFeedback(
        returncode=returncode,
        error_kind=primary_kind,
        has_warnings=bool(warnings),
        warnings=tuple(warnings),
        diagnostics=tuple(diagnostics),
        goals=goal_tuple,
        goal_fingerprint=fp,
        axioms_used=axioms_used,
        axiom_audit_present=axiom_found,
    )
