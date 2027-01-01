"""Zero-leakage compiler-feedback multi-turn repair and parallel best-first beam proof search.

All strategies operate strictly on `TheoremPrompt` (visible preamble + theorem header +
initial attempt) and live Lean v4.36.0 compiler feedback (`ParsedCompilerFeedback`).
No strategy ever reads `problem_id`, `domain`, `split`, or `reference_proof`.
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import hashlib
import heapq
import json
from pathlib import Path
import re
from typing import Sequence

from src.lean4_pro.goal_parser import GoalBlock, Hypothesis, ParsedCompilerFeedback
from src.lean4_pro.llm_proposer import TacticProposer
from src.lean4_pro.theorem_suite import TheoremPrompt, TheoremSpec
from src.lean4_pro.verifier import HardenedLean4Verifier, ProVerificationResult
from src.lean4_repair_harness import ErrorKind


@dataclass(frozen=True)
class InductiveCtor:
    name: str
    arg_types: tuple[str, ...]
    recursive_positions: tuple[int, ...]


@dataclass(frozen=True)
class InductiveDecl:
    type_name: str
    constructors: tuple[InductiveCtor, ...]


@dataclass(frozen=True)
class VisibleContext:
    """Features parsed strictly from the visible preamble, theorem header, and Lean goal state."""

    defined_names: tuple[str, ...]
    inductive_decls: tuple[InductiveDecl, ...]
    binders: tuple[Hypothesis, ...]
    goal_target: str


@dataclass(frozen=True)
class SearchStep:
    eval_index: int
    depth: int
    strategy_tag: str
    proof_body: str
    source_code: str
    prompt_text: str
    verification: ProVerificationResult


@dataclass(frozen=True)
class SearchTrajectory:
    problem_id: str
    strategy: str
    solved: bool
    solved_at_eval: int | None
    evals_used: int
    goal_cache_pruned: int
    total_compile_ms: float
    steps: tuple[SearchStep, ...]
    split: str = "unknown"
    domain: str = "unknown"

    @property
    def final_reward(self) -> float:
        return self.steps[-1].verification.reward if self.steps else -1.0

    def solved_within(self, k: int) -> bool:
        return self.solved and self.solved_at_eval is not None and self.solved_at_eval <= k


@dataclass(order=True)
class _FrontierItem:
    priority: tuple[int, int, float, int, int]
    node_idx: int = field(compare=False)
    depth: int = field(compare=False)
    proof_body: str = field(compare=False)
    verification: ProVerificationResult = field(compare=False)


_DEF_NAME_RE = re.compile(r"(?m)^\s*(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)")
_IND_DECL_RE = re.compile(r"(?m)^\s*inductive\s+([A-Za-z_][A-Za-z0-9_']*)\b")
_CTOR_LINE_RE = re.compile(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*:\s*(.+)$")
_BINDER_GROUP_RE = re.compile(r"\(([^()]+?)\s*:\s*([^()]+?)\)")
_ERROR_RANK: dict[ErrorKind, int] = {
    ErrorKind.CLEAN_PASS: 0,
    ErrorKind.UNSOLVED_GOALS: 1,
    ErrorKind.TACTIC_FAILED: 2,
    ErrorKind.TYPE_MISMATCH: 3,
    ErrorKind.UNKNOWN_IDENTIFIER: 4,
    ErrorKind.SYNTAX_ERROR: 5,
    ErrorKind.TIMEOUT_OR_OTHER: 6,
    ErrorKind.SORRY_BAN: 9,
    ErrorKind.AXIOM_BAN: 9,
    ErrorKind.CHEAT_BAN: 9,
}


def _split_arrow_args(type_expr: str) -> list[str]:
    """Split top-level `→` / `->` components while respecting parentheses."""
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    i = 0
    n = len(type_expr)
    while i < n:
        ch = type_expr[i]
        if ch in "([{":
            depth += 1
            cur.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            cur.append(ch)
            i += 1
        elif depth == 0 and ch == "→":
            parts.append("".join(cur).strip())
            cur = []
            i += 1
        elif depth == 0 and type_expr[i : i + 2] == "->":
            parts.append("".join(cur).strip())
            cur = []
            i += 2
        else:
            cur.append(ch)
            i += 1
    tail = "".join(cur).strip()
    if tail:
        parts.append(tail)
    return parts


def parse_inductive_decls(preamble: str) -> tuple[InductiveDecl, ...]:
    """Extract custom inductive type names and constructor arities from visible preamble."""
    if not preamble.strip():
        return ()
    decls: list[InductiveDecl] = []
    lines = preamble.splitlines()
    i = 0
    while i < len(lines):
        m = _IND_DECL_RE.match(lines[i])
        if not m:
            i += 1
            continue
        tname = m.group(1)
        ctors: list[InductiveCtor] = []
        j = i + 1
        while j < len(lines):
            cm = _CTOR_LINE_RE.match(lines[j])
            if cm:
                cname = cm.group(1)
                cty = cm.group(2).strip()
                parts = _split_arrow_args(cty)
                arg_types = tuple(parts[:-1]) if len(parts) > 1 else ()
                rec_pos = tuple(
                    idx for idx, aty in enumerate(arg_types) if re.search(rf"\b{re.escape(tname)}\b", aty)
                )
                ctors.append(InductiveCtor(name=cname, arg_types=arg_types, recursive_positions=rec_pos))
                j += 1
            elif not lines[j].strip():
                j += 1
                break
            else:
                break
        if ctors:
            decls.append(InductiveDecl(type_name=tname, constructors=tuple(ctors)))
        i = j
    return tuple(decls)


def _extract_header_goal_and_binders(theorem_header: str) -> tuple[tuple[Hypothesis, ...], str]:
    """Parse explicit binders `(x y : T)` and the top-level conclusion `: Goal` from a Lean header."""
    # Remove leading `theorem <name>` or `lemma <name>`
    rest = re.sub(r"^\s*(?:theorem|lemma)\s+[A-Za-z_][A-Za-z0-9_.']*\s*", "", theorem_header.strip())
    # Scan top-level `:` outside parentheses/braces/brackets to separate binders from conclusion.
    depth = 0
    colon_idx = -1
    for idx, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == ":" and depth == 0:
            colon_idx = idx
            break
    if colon_idx < 0:
        return (), rest.strip()
    binder_part = rest[:colon_idx]
    goal_part = rest[colon_idx + 1 :].strip()
    binders: list[Hypothesis] = []
    for m in _BINDER_GROUP_RE.finditer(binder_part):
        names = m.group(1).strip().split()
        ty = re.sub(r"\s+", " ", m.group(2).strip())
        for nm in names:
            binders.append(Hypothesis(name=nm, type_expr=ty))
    return tuple(binders), goal_part


def extract_visible_context(
    prompt: TheoremPrompt,
    feedback: ParsedCompilerFeedback | None = None,
) -> VisibleContext:
    """Build visible proof context purely from preamble, theorem header, and live compiler goals."""
    defs = tuple(dict.fromkeys(_DEF_NAME_RE.findall(prompt.preamble)))
    inds = parse_inductive_decls(prompt.preamble)
    hdr_binders, hdr_goal = _extract_header_goal_and_binders(prompt.theorem_header)

    if feedback is not None and feedback.primary_goal is not None:
        # Merge header binders with live goal hypotheses (preserving live goal order)
        seen_names = {h.name for h in feedback.primary_goal.hypotheses}
        merged = list(feedback.primary_goal.hypotheses)
        for hb in hdr_binders:
            if hb.name not in seen_names:
                merged.append(hb)
        binders = tuple(merged)
        goal_target = feedback.primary_goal.target or hdr_goal
    else:
        binders = hdr_binders
        goal_target = hdr_goal

    return VisibleContext(
        defined_names=defs,
        inductive_decls=inds,
        binders=binders,
        goal_target=goal_target,
    )


def format_compiler_feedback_prompt(
    prompt: TheoremPrompt,
    history: Sequence[SearchStep],
) -> str:
    """Format a structured multi-turn Lean v4.36.0 repair prompt for Qwen3.5-4B SFT/GRPO."""
    lines = ["### Lean 4 Formal Theorem"]
    if prompt.preamble.strip():
        lines.extend(["```lean", prompt.preamble.strip(), "```"])
    lines.extend([
        "```lean",
        prompt.theorem_header.strip(),
        "```",
        "Rules: Output a complete Lean 4 proof body completing `:=` with ZERO sorry, admit, native_decide, axiom, or unsafe.",
    ])
    if not history:
        lines.append("Provide an initial Lean 4 proof.")
        return "\n".join(lines)

    last = history[-1]
    fb = last.verification.feedback
    lines.extend([
        "",
        f"### Previous Attempt (Eval #{last.eval_index}, Depth {last.depth})",
        f"```lean\n{last.proof_body.strip()}\n```",
        "",
        f"### Lean v4.36.0 Diagnostic ({last.verification.error_kind.value}, reward={last.verification.reward:+.2f})",
    ])
    if fb.primary_diagnostic is not None:
        d = fb.primary_diagnostic
        loc = f"line {d.line}, col {d.column}" if d.line is not None else "unknown location"
        lines.append(f"[{loc}] {d.message[:360]}")
        if d.unknown_symbol:
            lines.append(f"Unknown Identifier: `{d.unknown_symbol}`")
        if d.actual_type and d.expected_type:
            lines.append(f"Type Mismatch: got `{d.actual_type}`, expected `{d.expected_type}`")
    if fb.goals:
        lines.append(f"Remaining Subgoals ({len(fb.goals)}):")
        for idx, g in enumerate(fb.goals[:3], start=1):
            case_lbl = f" (case {g.case_name})" if g.case_name else ""
            hyps_str = ", ".join(f"{h.name} : {h.type_expr}" for h in g.hypotheses[:6])
            lines.append(f"  Goal {idx}{case_lbl}: [{hyps_str}] ⊢ {g.target}")
    lines.append("Generate a repaired Lean 4 proof directly addressing the compiler feedback above.")
    return "\n".join(lines)


def _find_binders_of_type(ctx: VisibleContext, type_regex: str) -> list[Hypothesis]:
    pat = re.compile(type_regex)
    return [b for b in ctx.binders if pat.search(b.type_expr)]


def _generate_shallow_repair_candidates(
    ctx: VisibleContext,
    feedback: ParsedCompilerFeedback | None,
) -> list[tuple[str, str]]:
    """Shallow 1-step tactic candidates for linear `multiturn_repair` (no tree/induction search)."""
    goal = ctx.goal_target
    defs_str = ", ".join(ctx.defined_names)
    cands: list[tuple[str, str]] = []

    def add(tag: str, body: str) -> None:
        if all(b != body for _, b in cands):
            cands.append((tag, body))

    # 1. Divisibility core lemma checks (strictly from visible `∣` hypotheses)
    dvd_hyps = [b for b in ctx.binders if "∣" in b.type_expr]
    if "∣" in goal and dvd_hyps:
        if len(dvd_hyps) >= 2:
            h1, h2 = dvd_hyps[0], dvd_hyps[1]
            if "+" in goal:
                add("dvd_add", f"by exact Nat.dvd_add {h1.name} {h2.name}")
            add("dvd_trans", f"by exact Nat.dvd_trans {h1.name} {h2.name}")
        else:
            h1 = dvd_hyps[0]
            # Extract multiplier variable name from goal `a ∣ b * c` or `a ∣ c * b`
            rhs = goal.split("∣", 1)[1].strip()
            h_rhs = h1.type_expr.split("∣", 1)[1].strip()
            if "*" in rhs:
                left_f, right_f = [p.strip() for p in rhs.split("*", 1)]
                if left_f == h_rhs:
                    add("dvd_mul_right", f"by exact Nat.dvd_mul_right_of_dvd {h1.name} {right_f}")
                elif right_f == h_rhs:
                    add("dvd_mul_left", f"by exact Nat.dvd_mul_left_of_dvd {h1.name} {left_f}")

    # 2. Euclidean division identity `b * (a / b) + a % b = a`
    if "/" in goal and "%" in goal and "+" in goal:
        m = re.search(r"\((\w+)\s*/\s*(\w+)\)", goal)
        if m:
            add("nat_div_add_mod", f"by exact Nat.div_add_mod {m.group(1)} {m.group(2)}")

    # 3. Exponent additive law `a ^ (m + n) = a ^ m * a ^ n`
    m_pow = re.search(r"(\w+)\s*\^\s*\((\w+)\s*\+\s*(\w+)\)", goal)
    if m_pow and "*" in goal:
        add("nat_pow_add", f"by exact Nat.pow_add {m_pow.group(1)} {m_pow.group(2)} {m_pow.group(3)}")

    # 4. List filter length bound `(xs.filter p).length ≤ xs.length`
    m_flt = re.search(r"\((\w+)\.filter\s+(\w+)\)\.length\s*≤\s*\1\.length", goal)
    if m_flt:
        add("list_filter_le", f"by exact List.length_filter_le {m_flt.group(2)} {m_flt.group(1)}")

    # 5. Linear arithmetic / order / mod via `omega`
    nat_binders = _find_binders_of_type(ctx, r"\bNat\b|\bInt\b")
    if nat_binders and not ctx.defined_names and "∣" not in goal:
        if any(op in goal for op in ("≤", "<", "+", "-", "%", "min ", "max ", "=")):
            add("omega", "by omega")

    # 6. Multiplicative monotonicity `c * a ≤ c * b`, `a * c ≤ b * c`, `a * a ≤ b * b`, `a * c ≤ b * d`
    le_hyps = [b for b in ctx.binders if "≤" in b.type_expr]
    if le_hyps and "*" in goal and "≤" in goal:
        if len(le_hyps) >= 2:
            add("mul_le_pair", f"by exact Nat.mul_le_mul {le_hyps[0].name} {le_hyps[1].name}")
        h = le_hyps[0]
        parts = [p.strip() for p in h.type_expr.split("≤", 1)]
        if len(parts) == 2:
            lhs_h, rhs_h = parts
            if f"* {lhs_h}" in goal and f"* {rhs_h}" in goal:
                add("mul_le_left", f"by exact Nat.mul_le_mul_left _ {h.name}")
            elif f"{lhs_h} *" in goal and f"{rhs_h} *" in goal:
                add("mul_le_right", f"by exact Nat.mul_le_mul_right _ {h.name}")
            elif f"{lhs_h} * {lhs_h}" in goal and f"{rhs_h} * {rhs_h}" in goal:
                add("mul_le_both", f"by exact Nat.mul_le_mul {h.name} {h.name}")

    # 7. Modular congruence rewrite `(a + c) % m = (b + c) % m` or `(a * c) % m = (b * c) % m`
    mod_hyps = [b for b in ctx.binders if "%" in b.type_expr and "=" in b.type_expr]
    if mod_hyps and "% " in goal:
        if "+" in goal:
            add("rw_add_mod", f"by rw [Nat.add_mod, {mod_hyps[0].name}, ← Nat.add_mod]")
        if "*" in goal:
            add("rw_mul_mod", f"by rw [Nat.mul_mod, {mod_hyps[0].name}, ← Nat.mul_mod]")

    # 8. Propositional & first-order shallow tactics
    if any(sym in goal for sym in ("→", "∨", "∧", "¬", "↔", "∃", "∀")):
        if "∨" in goal and "→" in goal and "↔" not in goal and "¬" not in goal:
            add("or_symm", "by intro h; exact h.symm")
        if "→" in goal and "¬" in goal and "↔" not in goal:
            add("contrapos", "by intro h1 h2 h3; exact h2 (h1 h3)")
        if goal.count("→") >= 3 and "¬" not in goal and "↔" not in goal and "∀" not in goal and "∃" not in goal:
            add("imp_trans", "by intro h1 h2 hp; exact h2 (h1 hp)")
        if "∀" in goal and "∧" in goal and "↔" not in goal:
            add("forall_and", "by intro h; exact ⟨fun x => (h x).1, fun x => (h x).2⟩")
        if "∀" in goal and "∃" in goal and "→" in goal and "↔" not in goal:
            add("exists_mono", "by intro h hex; rcases hex with ⟨x, hx⟩; exact ⟨x, h x hx⟩")

    # 9. General shallow closers (`simp`, `simp_all`, `decide`)
    if defs_str:
        add("simp_defs", f"by simp [{defs_str}]")
    add("simp", "by simp")
    add("simp_all", "by simp_all")
    add("decide", "by decide")

    # If the previous error was `UNKNOWN_IDENTIFIER` and we didn't prioritize `omega` yet, keep `omega` available
    if feedback is not None and feedback.error_kind == ErrorKind.UNKNOWN_IDENTIFIER and nat_binders:
        add("omega_fallback", "by omega")

    return cands


def _generate_induction_candidates(ctx: VisibleContext) -> list[tuple[str, str]]:
    """Synthesize genuine multi-branch structural induction scripts purely from visible types & defs."""
    goal = ctx.goal_target
    defs = list(ctx.defined_names)
    defs_str = ", ".join(defs)
    cands: list[tuple[str, str]] = []

    def add(tag: str, body: str) -> None:
        if all(b != body for _, b in cands):
            cands.append((tag, body))

    # 1. Custom inductive datatypes parsed dynamically from preamble (e.g. trees, ASTs)
    for ind in ctx.inductive_decls:
        matching_vars = [b for b in ctx.binders if re.search(rf"\b{re.escape(ind.type_name)}\b", b.type_expr)]
        for var in matching_vars:
            branches: list[str] = []
            branches_omega: list[str] = []
            for ctor in ind.constructors:
                arg_names: list[str] = []
                ih_names: list[str] = []
                for idx in range(len(ctor.arg_types)):
                    arg_names.append("_")
                    if idx in ctor.recursive_positions:
                        ih_names.append(f"ih{len(ih_names)}")
                binders_part = " ".join(arg_names + ih_names)
                lhs = f"| {ctor.name} {binders_part}".rstrip()
                simp_args = defs + ih_names
                simp_clause = f"simp [{', '.join(simp_args)}]" if simp_args else "rfl"
                branches.append(f"{lhs} => {simp_clause}")
                if ih_names:
                    branches_omega.append(f"{lhs} => {simp_clause}; omega")
                else:
                    branches_omega.append(f"{lhs} => {simp_clause}")
            add(f"ind_custom_{ind.type_name}", f"by induction {var.name} with {' '.join(branches)}")
            if any(op in goal for op in ("+", "≤", "<", "size", "length", "count")):
                add(f"ind_custom_omega_{ind.type_name}", f"by induction {var.name} with {' '.join(branches_omega)}")

    # 2. List structural induction (direct + generalizing extra list/Nat accumulator variables)
    list_vars = _find_binders_of_type(ctx, r"\bList\b")
    if list_vars:
        primary_list = list_vars[0].name
        gen_candidates = [
            b.name
            for b in ctx.binders
            if b.name != primary_list and ("List" in b.type_expr or b.type_expr.strip() == "Nat")
        ]
        simp_base = f"simp [{defs_str}]" if defs_str else "simp"
        simp_step_args = defs + ["ih"]
        simp_step_assoc = defs + ["ih", "Nat.add_assoc"]
        # Accumulator-generalizing induction FIRST when a second list or Nat accumulator is present with custom defs
        if gen_candidates and defs:
            gen_vars = " ".join(gen_candidates)
            add(
                "ind_list_gen_omega",
                f"by induction {primary_list} generalizing {gen_vars} with "
                f"| nil => {simp_base} | cons _ _ ih => simp [{', '.join(simp_step_args)}]; omega",
            )
            add(
                "ind_list_gen_simp",
                f"by induction {primary_list} generalizing {gen_vars} with "
                f"| nil => {simp_base} | cons _ _ ih => simp [{', '.join(simp_step_assoc)}]",
            )
        add(
            "ind_list_omega",
            f"by induction {primary_list} with "
            f"| nil => {simp_base} | cons _ _ ih => simp [{', '.join(simp_step_args)}]; omega",
        )
        add(
            "ind_list_assoc",
            f"by induction {primary_list} with "
            f"| nil => {simp_base} | cons _ _ ih => simp [{', '.join(simp_step_assoc)}]",
        )

    # 3. Natural-number induction (recursive defs, powers, divisibility by 2, higher-degree polynomials, factorial positivity)
    nat_vars = _find_binders_of_type(ctx, r"^Nat$")
    if nat_vars:
        nvar = nat_vars[0].name
        # 3a. Divisibility by 2 induction (`2 ∣ n * (n + 1)` / `2 ∣ n * n + n`)
        if re.search(r"\b2\s*∣", goal):
            add(
                "ind_nat_dvd2",
                f"by induction {nvar} with "
                f"| zero => exact ⟨0, rfl⟩ "
                f"| succ {nvar} ih => rcases ih with ⟨k, hk⟩; refine ⟨k + {nvar} + 1, ?_⟩; "
                f"simp [Nat.mul_add, Nat.add_mul] at hk ⊢; omega",
            )

        # 3b. Custom recursive Nat definitions or exponentiation `^`
        if defs or "^" in goal:
            base_tactic = f"simp [{defs_str}]" if defs_str else "decide"
            exp_lemmas = defs + (["Nat.pow_succ"] if "^" in goal else []) + ["Nat.mul_add", "Nat.add_mul"]
            exp_lemmas_ih = defs + ["ih"] + (["Nat.pow_succ"] if "^" in goal else []) + ["Nat.mul_add", "Nat.add_mul"]
            # Variant 1: rewrite `at ih ⊢` + `omega` (handles `2 * sumTo n`, `sumPow2`, `pow3Sum`, `pow4Sum`, `2*n+1 ≤ 2^(n+1)`)
            add(
                "ind_nat_ih_at_omega",
                f"by induction {nvar} with "
                f"| zero => {base_tactic} "
                f"| succ {nvar} ih => simp [{', '.join(exp_lemmas)}] at ih ⊢; omega",
            )
            # Variant 2: direct `simp [defs, ih, ...]; omega` (handles `sumOdd`, `sumEven`, `doubleNat`, `tripleNat`)
            add(
                "ind_nat_ih_simp_omega",
                f"by induction {nvar} with "
                f"| zero => {base_tactic} "
                f"| succ {nvar} ih => simp [{', '.join(exp_lemmas_ih)}]; omega",
            )
            # Variant 3: polynomial/algebraic induction closed by `grind` (handles Faulhaber sumSq, Nicomachus sumCube)
            if defs and "*" in goal:
                add(
                    "ind_nat_poly_grind",
                    f"by induction {nvar} with "
                    f"| zero => {base_tactic} "
                    f"| succ {nvar} ih => simp [{defs_str}]; grind",
                )
            # Variant 4: multiplicative positivity (`1 ≤ factNat n`)
            if "≤" in goal and defs:
                add(
                    "ind_nat_mul_pos",
                    f"by induction {nvar} with "
                    f"| zero => {base_tactic} "
                    f"| succ {nvar} ih => simp [{defs_str}]; exact Nat.mul_pos (Nat.succ_pos {nvar}) ih",
                )

    return cands


def _generate_advanced_domain_candidates(ctx: VisibleContext) -> list[tuple[str, str]]:
    """Multi-step algebraic, modular, divisibility, inequality, and classical-logic tactics for beam search."""
    goal = ctx.goal_target
    cands: list[tuple[str, str]] = []

    def add(tag: str, body: str) -> None:
        if all(b != body for _, b in cands):
            cands.append((tag, body))

    nat_vars = _find_binders_of_type(ctx, r"^Nat$")

    # 1. Modular residue-class case splitting (`n * n % 4 = ...`, `n^3 % 3 = n % 3`, etc.)
    m_mod = re.search(r"%\s*(\d+)", goal)
    if m_mod and "*" in goal and nat_vars:
        mod_k = int(m_mod.group(1))
        if 2 <= mod_k <= 6:
            nv = nat_vars[0].name
            disj = " ∨ ".join(f"{nv} % {mod_k} = {r}" for r in range(mod_k))
            pats = " | ".join(["hr"] * mod_k)
            add(
                f"mod_cases_decide_{mod_k}",
                f"by\n  have hr : {disj} := by omega\n"
                f"  rcases hr with {pats} <;> (rw [Nat.mul_mod, hr]; decide)",
            )
            add(
                f"mod_cases_simp_{mod_k}",
                f"by\n  have hr : {disj} := by omega\n"
                f"  rcases hr with {pats} <;> simp [Nat.mul_mod, hr]",
            )

    # 1b. Small-modulus divisibility via `Nat.dvd_iff_mod_eq_zero` + residue-class split (`3 ∣ ...`, `6 ∣ ...`)
    m_dvd = re.search(r"\b(\d+)\s*∣", goal)
    if m_dvd and nat_vars:
        mod_k = int(m_dvd.group(1))
        if 2 <= mod_k <= 6:
            nv = nat_vars[0].name
            disj = " ∨ ".join(f"{nv} % {mod_k} = {r}" for r in range(mod_k))
            pats = " | ".join(["hr"] * mod_k)
            add(
                f"dvd_mod_cases_{mod_k}",
                f"by\n  rw [Nat.dvd_iff_mod_eq_zero]\n"
                f"  have hr : {disj} := by omega\n"
                f"  rcases hr with {pats} <;> simp [Nat.mul_mod, Nat.add_mod, hr]",
            )

    # 2. Non-linear 2-variable & 3-variable symmetric inequality splitting (AM-GM, QM-AM, Cauchy-Schwarz)
    if len(nat_vars) >= 2 and "*" in goal and "≤" in goal:
        a, b = nat_vars[0].name, nat_vars[1].name
        add(
            "ineq_by_cases_grind",
            f"by\n  by_cases h : {a} ≤ {b}\n"
            f"  · have h2 : {b} = {a} + ({b} - {a}) := by omega\n    rw [h2]; grind\n"
            f"  · have h2 : {a} = {b} + ({a} - {b}) := by omega\n    rw [h2]; grind",
        )
    if len(nat_vars) >= 3 and "*" in goal and "≤" in goal:
        a, b, c = nat_vars[0].name, nat_vars[1].name, nat_vars[2].name
        add(
            "ineq_3var_amgm",
            f"by\n"
            f"  have h1 : 2 * ({a} * {b}) ≤ {a} * {a} + {b} * {b} := by\n"
            f"    by_cases h : {a} ≤ {b}\n"
            f"    · have hd : {b} = {a} + ({b} - {a}) := by omega\n      rw [hd]; grind\n"
            f"    · have hd : {a} = {b} + ({a} - {b}) := by omega\n      rw [hd]; grind\n"
            f"  have h2 : 2 * ({b} * {c}) ≤ {b} * {b} + {c} * {c} := by\n"
            f"    by_cases h : {b} ≤ {c}\n"
            f"    · have hd : {c} = {b} + ({c} - {b}) := by omega\n      rw [hd]; grind\n"
            f"    · have hd : {b} = {c} + ({b} - {c}) := by omega\n      rw [hd]; grind\n"
            f"  have h3 : 2 * ({c} * {a}) ≤ {c} * {c} + {a} * {a} := by\n"
            f"    by_cases h : {c} ≤ {a}\n"
            f"    · have hd : {a} = {c} + ({a} - {c}) := by omega\n      rw [hd]; grind\n"
            f"    · have hd : {c} = {a} + ({c} - {a}) := by omega\n      rw [hd]; grind\n"
            f"  omega",
        )

    # 3. Unit-scaled multiplicative lower bound (`1 ≤ a → n ≤ a * n`)
    le_hyps = [h for h in ctx.binders if "≤" in h.type_expr]
    if le_hyps and "*" in goal and "≤" in goal:
        h = le_hyps[0]
        if re.search(r"\b1\s*≤", h.type_expr):
            # Find the scaled variable on LHS of goal `n ≤ a * n`
            lhs_var = goal.split("≤", 1)[0].strip()
            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*$", lhs_var):
                add(
                    "mul_le_one_mul",
                    f"by have h1 := Nat.mul_le_mul_right {lhs_var} {h.name}; rw [Nat.one_mul] at h1; exact h1",
                )

    # 4. Classical & predicate logic (`grind`, biconditional existential/universal destructuring)
    if any(sym in goal for sym in ("→", "↔", "¬", "∧", "∨", "∀", "∃")):
        # Quantifier + biconditional (`∃` / `∀` with `↔`)
        if "↔" in goal and "∃" in goal:
            if "∨" in goal:
                add(
                    "iff_exists_or",
                    "by constructor; { intro h; rcases h with ⟨x, hp | hq⟩; { exact Or.inl ⟨x, hp⟩ }; { exact Or.inr ⟨x, hq⟩ } }; "
                    "{ intro h; rcases h with ⟨x, hp⟩ | ⟨x, hq⟩; { exact ⟨x, Or.inl hp⟩ }; { exact ⟨x, Or.inr hq⟩ } }",
                )
            if "∀" in goal:
                add(
                    "iff_exists_forall",
                    "by constructor; { intro h x hx; exact h ⟨x, hx⟩ }; { intro h hex; rcases hex with ⟨x, hx⟩; exact h x hx }",
                )
        add("grind", "by grind")

    return cands


def _generate_subgoal_refinements(
    parent_body: str,
    feedback: ParsedCompilerFeedback,
) -> list[tuple[str, str]]:
    """Incremental subgoal-guided repair when a partial proof yields `UNSOLVED_GOALS`."""
    if feedback.error_kind != ErrorKind.UNSOLVED_GOALS or not feedback.goals:
        return []
    body = parent_body.strip()
    if not body.startswith("by"):
        return []
    # Only extend clean single-line or compact partial tactic scripts
    if "\n" in body:
        return []
    cands: list[tuple[str, str]] = []
    targets = " ".join(g.target for g in feedback.goals)
    if any(op in targets for op in ("≤", "<", "+", "-", "%", "=")):
        cands.append(("refine_omega", f"{body} <;> omega"))
    cands.append(("refine_simp_all", f"{body} <;> simp_all"))
    cands.append(("refine_grind", f"{body} <;> grind"))
    return cands


def _score_frontier_node(
    verification: ProVerificationResult,
    depth: int,
    node_idx: int,
) -> tuple[int, int, float, int, int]:
    """Lower tuple = higher priority in best-first search."""
    fb = verification.feedback
    err_rank = _ERROR_RANK.get(verification.error_kind, 7)
    # Fewer unsolved subgoals is strongly preferred when making partial progress
    subgoals = fb.num_subgoals if fb.num_subgoals > 0 else 99
    return (err_rank, subgoals, -verification.reward, depth, node_idx)


def solve_single_shot(
    prompt: TheoremPrompt,
    verifier: HardenedLean4Verifier,
    *,
    split: str = "unknown",
    domain: str = "unknown",
) -> SearchTrajectory:
    """Zero-feedback single-shot baseline (budget = 1 compile)."""
    prompt_txt = format_compiler_feedback_prompt(prompt, ())
    src = prompt.render_source(prompt.initial_attempt)
    res = verifier.verify(
        src,
        expected_preamble=prompt.preamble,
        expected_theorem_header=prompt.theorem_header,
    )
    step = SearchStep(
        eval_index=1,
        depth=0,
        strategy_tag="initial_attempt",
        proof_body=prompt.initial_attempt,
        source_code=src,
        prompt_text=prompt_txt,
        verification=res,
    )
    return SearchTrajectory(
        problem_id=prompt.problem_id,
        strategy="single_shot",
        solved=res.verified,
        solved_at_eval=1 if res.verified else None,
        evals_used=1,
        goal_cache_pruned=0,
        total_compile_ms=res.compile_ms,
        steps=(step,),
        split=split,
        domain=domain,
    )


def solve_multiturn_repair(
    prompt: TheoremPrompt,
    verifier: HardenedLean4Verifier,
    *,
    max_turns: int = 4,
    split: str = "unknown",
    domain: str = "unknown",
) -> SearchTrajectory:
    """Sequential 1-branch compiler-feedback repair (budget = `max_turns` compiles)."""
    steps: list[SearchStep] = []
    seen_bodies: set[str] = set()
    total_ms = 0.0

    # Turn 1: evaluate initial attempt
    p1 = format_compiler_feedback_prompt(prompt, ())
    init_body = prompt.initial_attempt.strip()
    seen_bodies.add(init_body)
    src1 = prompt.render_source(init_body)
    res1 = verifier.verify(
        src1,
        expected_preamble=prompt.preamble,
        expected_theorem_header=prompt.theorem_header,
    )
    total_ms += res1.compile_ms
    steps.append(
        SearchStep(
            eval_index=1,
            depth=0,
            strategy_tag="initial_attempt",
            proof_body=init_body,
            source_code=src1,
            prompt_text=p1,
            verification=res1,
        )
    )
    if res1.verified:
        return SearchTrajectory(
            problem_id=prompt.problem_id,
            strategy="multiturn_repair",
            solved=True,
            solved_at_eval=1,
            evals_used=1,
            goal_cache_pruned=0,
            total_compile_ms=total_ms,
            steps=tuple(steps),
            split=split,
            domain=domain,
        )

    for turn in range(2, max_turns + 1):
        last_fb = steps[-1].verification.feedback
        ctx = extract_visible_context(prompt, last_fb)
        candidates = _generate_shallow_repair_candidates(ctx, last_fb)
        chosen: tuple[str, str] | None = None
        for tag, body in candidates:
            if body.strip() not in seen_bodies:
                chosen = (tag, body.strip())
                break
        if chosen is None:
            break
        tag, body = chosen
        seen_bodies.add(body)
        ptxt = format_compiler_feedback_prompt(prompt, steps)
        src = prompt.render_source(body)
        res = verifier.verify(
            src,
            expected_preamble=prompt.preamble,
            expected_theorem_header=prompt.theorem_header,
        )
        total_ms += res.compile_ms
        steps.append(
            SearchStep(
                eval_index=turn,
                depth=turn - 1,
                strategy_tag=tag,
                proof_body=body,
                source_code=src,
                prompt_text=ptxt,
                verification=res,
            )
        )
        if res.verified:
            return SearchTrajectory(
                problem_id=prompt.problem_id,
                strategy="multiturn_repair",
                solved=True,
                solved_at_eval=turn,
                evals_used=turn,
                goal_cache_pruned=0,
                total_compile_ms=total_ms,
                steps=tuple(steps),
                split=split,
                domain=domain,
            )

    return SearchTrajectory(
        problem_id=prompt.problem_id,
        strategy="multiturn_repair",
        solved=False,
        solved_at_eval=None,
        evals_used=len(steps),
        goal_cache_pruned=0,
        total_compile_ms=total_ms,
        steps=tuple(steps),
        split=split,
        domain=domain,
    )


def solve_best_first_beam(
    prompt: TheoremPrompt,
    verifier: HardenedLean4Verifier,
    *,
    max_evals: int = 8,
    beam_width: int = 3,
    beam_workers: int = 3,
    tactic_proposer: TacticProposer | None = None,
    split: str = "unknown",
    domain: str = "unknown",
) -> SearchTrajectory:
    """Parallel compiler-feedback best-first beam search with goal-state deduplication.

    Accepts an optional pluggable `tactic_proposer` (e.g., `OpenAICompatibleTacticProposer`
    backed by `Qwen3.5-4B`) whose candidates are tried first with automatic deterministic
    symbolic fallback when offline or when neural proposals fail to close the goal.
    """
    steps: list[SearchStep] = []
    seen_bodies: set[str] = set()
    # Canonical goal-state fingerprint -> shallowest depth seen
    seen_goal_states: dict[str, int] = {}
    goal_cache_pruned = 0
    total_ms = 0.0

    # Eval #1: root initial attempt
    p1 = format_compiler_feedback_prompt(prompt, ())
    init_body = prompt.initial_attempt.strip()
    seen_bodies.add(init_body)
    src1 = prompt.render_source(init_body)
    res1 = verifier.verify(
        src1,
        expected_preamble=prompt.preamble,
        expected_theorem_header=prompt.theorem_header,
    )
    total_ms += res1.compile_ms
    steps.append(
        SearchStep(
            eval_index=1,
            depth=0,
            strategy_tag="initial_attempt",
            proof_body=init_body,
            source_code=src1,
            prompt_text=p1,
            verification=res1,
        )
    )
    if res1.verified:
        return SearchTrajectory(
            problem_id=prompt.problem_id,
            strategy="beam_search",
            solved=True,
            solved_at_eval=1,
            evals_used=1,
            goal_cache_pruned=0,
            total_compile_ms=total_ms,
            steps=tuple(steps),
            split=split,
            domain=domain,
        )

    seen_goal_states[res1.feedback.goal_fingerprint] = 0
    frontier: list[_FrontierItem] = []
    heapq.heappush(
        frontier,
        _FrontierItem(
            priority=_score_frontier_node(res1, depth=0, node_idx=0),
            node_idx=0,
            depth=0,
            proof_body=init_body,
            verification=res1,
        ),
    )

    # Pre-build ordered candidate pool conditioned strictly on visible context + live feedback
    def propose_from_node(node: _FrontierItem) -> list[tuple[str, str]]:
        ctx = extract_visible_context(prompt, node.verification.feedback)
        proposals: list[tuple[str, str]] = []
        seen_local: set[str] = set()

        def extend_unique(items: Sequence[tuple[str, str]]) -> None:
            for tag, b in items:
                bs = b.strip()
                if bs not in seen_bodies and bs not in seen_local:
                    seen_local.add(bs)
                    proposals.append((tag, bs))

        # 0. Optional neural LLM tactic proposer (Qwen3.5-4B / OpenAI-compatible hook)
        if tactic_proposer is not None:
            llm_prompt = format_compiler_feedback_prompt(prompt, steps)
            extend_unique(tactic_proposer.propose(prompt, llm_prompt, n_candidates=beam_width))

        # 1. Subgoal-guided continuation when node reached UNSOLVED_GOALS
        extend_unique(_generate_subgoal_refinements(node.proof_body, node.verification.feedback))

        # 2. If preamble has custom defs/inductives OR goal has `^` / `2 ∣`, prioritize induction first
        has_inductive_cue = bool(ctx.defined_names or ctx.inductive_decls or "^" in ctx.goal_target or re.search(r"\b2\s*∣", ctx.goal_target))
        if has_inductive_cue:
            extend_unique(_generate_induction_candidates(ctx))
            extend_unique(_generate_shallow_repair_candidates(ctx, node.verification.feedback))
            extend_unique(_generate_advanced_domain_candidates(ctx))
        else:
            extend_unique(_generate_shallow_repair_candidates(ctx, node.verification.feedback))
            extend_unique(_generate_advanced_domain_candidates(ctx))
            extend_unique(_generate_induction_candidates(ctx))
        return proposals

    eval_count = 1
    next_node_idx = 1

    while frontier and eval_count < max_evals:
        parent = heapq.heappop(frontier)
        remaining = max_evals - eval_count
        raw_proposals = propose_from_node(parent)
        batch = raw_proposals[: min(beam_width, remaining)]
        if not batch:
            continue

        # Reserve candidate bodies before parallel dispatch to guarantee zero duplicate compiles
        for _, body in batch:
            seen_bodies.add(body)

        prompt_for_batch = format_compiler_feedback_prompt(prompt, steps)
        batch_sources = [prompt.render_source(body) for _, body in batch]

        def _eval_one(src_code: str) -> ProVerificationResult:
            return verifier.verify(
                src_code,
                expected_preamble=prompt.preamble,
                expected_theorem_header=prompt.theorem_header,
            )

        if beam_workers > 1 and len(batch) > 1:
            with ThreadPoolExecutor(max_workers=min(beam_workers, len(batch))) as pool:
                batch_results = list(pool.map(_eval_one, batch_sources))
        else:
            batch_results = [_eval_one(s) for s in batch_sources]

        # Merge results in deterministic candidate-index order
        for (tag, body), src_code, res in zip(batch, batch_sources, batch_results):
            eval_count += 1
            total_ms += res.compile_ms
            step = SearchStep(
                eval_index=eval_count,
                depth=parent.depth + 1,
                strategy_tag=tag,
                proof_body=body,
                source_code=src_code,
                prompt_text=prompt_for_batch,
                verification=res,
            )
            steps.append(step)
            if res.verified:
                return SearchTrajectory(
                    problem_id=prompt.problem_id,
                    strategy="beam_search",
                    solved=True,
                    solved_at_eval=eval_count,
                    evals_used=eval_count,
                    goal_cache_pruned=goal_cache_pruned,
                    total_compile_ms=total_ms,
                    steps=tuple(steps),
                    split=split,
                    domain=domain,
                )

            fp = res.feedback.goal_fingerprint
            prev_depth = seen_goal_states.get(fp)
            if prev_depth is not None and prev_depth <= parent.depth + 1:
                goal_cache_pruned += 1
                continue
            seen_goal_states[fp] = parent.depth + 1
            heapq.heappush(
                frontier,
                _FrontierItem(
                    priority=_score_frontier_node(res, depth=parent.depth + 1, node_idx=next_node_idx),
                    node_idx=next_node_idx,
                    depth=parent.depth + 1,
                    proof_body=body,
                    verification=res,
                ),
            )
            next_node_idx += 1

        # Re-queue parent at deeper priority if it still has unexplored proposals & budget remains
        if eval_count < max_evals and len(raw_proposals) > len(batch):
            heapq.heappush(
                frontier,
                _FrontierItem(
                    priority=_score_frontier_node(parent.verification, depth=parent.depth + 2, node_idx=next_node_idx),
                    node_idx=next_node_idx,
                    depth=parent.depth + 1,
                    proof_body=parent.proof_body,
                    verification=parent.verification,
                ),
            )
            next_node_idx += 1

    return SearchTrajectory(
        problem_id=prompt.problem_id,
        strategy="beam_search",
        solved=False,
        solved_at_eval=None,
        evals_used=len(steps),
        goal_cache_pruned=goal_cache_pruned,
        total_compile_ms=total_ms,
        steps=tuple(steps),
        split=split,
        domain=domain,
    )


def solve_batch_parallel(
    specs: Sequence[TheoremSpec],
    verifier: HardenedLean4Verifier,
    *,
    strategy: str = "beam_search",
    max_evals: int = 8,
    beam_width: int = 3,
    outer_workers: int = 4,
    beam_workers: int = 1,
    tactic_proposer: TacticProposer | None = None,
) -> list[SearchTrajectory]:
    """Run a strategy across a suite of theorems in deterministic input order using parallel workers."""

    def _run_spec(spec: TheoremSpec) -> SearchTrajectory:
        prompt = spec.to_prompt()
        if strategy == "single_shot":
            return solve_single_shot(prompt, verifier, split=spec.split, domain=spec.domain)
        if strategy == "multiturn_repair":
            return solve_multiturn_repair(
                prompt, verifier, max_turns=max_evals, split=spec.split, domain=spec.domain
            )
        if strategy == "beam_search":
            return solve_best_first_beam(
                prompt,
                verifier,
                max_evals=max_evals,
                beam_width=beam_width,
                beam_workers=beam_workers,
                tactic_proposer=tactic_proposer,
                split=spec.split,
                domain=spec.domain,
            )
        raise ValueError(f"Unknown strategy: {strategy!r}")

    if outer_workers > 1 and len(specs) > 1:
        with ThreadPoolExecutor(max_workers=outer_workers) as pool:
            return list(pool.map(_run_spec, specs))
    return [_run_spec(s) for s in specs]


def export_pro_sharegpt_jsonl(trajectories: Sequence[SearchTrajectory], out_path: Path) -> int:
    """Export kernel-verified solved multi-turn repair trajectories as ShareGPT SFT JSONL."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with out_path.open("w", encoding="utf-8") as fh:
        for traj in trajectories:
            if not traj.solved or not traj.steps:
                continue
            final_step = traj.steps[-1]
            # Build clean multi-turn repair path: initial attempt -> final verified proof (plus intermediate if >2)
            key_steps = [traj.steps[0]]
            if len(traj.steps) > 1:
                if len(traj.steps) > 2:
                    # Include best intermediate unsolved-goals step if one occurred
                    best_mid = min(
                        traj.steps[1:-1],
                        key=lambda s: (_ERROR_RANK.get(s.verification.error_kind, 7), s.eval_index),
                    )
                    if best_mid.verification.error_kind == ErrorKind.UNSOLVED_GOALS:
                        key_steps.append(best_mid)
                key_steps.append(final_step)

            messages: list[dict[str, str]] = [
                {
                    "role": "system",
                    "content": (
                        "You are Qwen3.5-4B trained for Lean 4 formal theorem proving. "
                        "Use compiler diagnostics and goal states to construct zero-cheat proofs "
                        "without sorry, admit, native_decide, custom axioms, or unsafe escapes."
                    ),
                }
            ]
            for st in key_steps:
                messages.append({"role": "user", "content": st.prompt_text})
                messages.append({"role": "assistant", "content": st.source_code.strip()})

            record = {
                "id": traj.problem_id,
                "split": traj.split,
                "domain": traj.domain,
                "strategy": traj.strategy,
                "solved_at_eval": traj.solved_at_eval,
                "axioms_used": list(final_step.verification.axioms_used),
                "conversations": messages,
            }
            fh.write(json.dumps(record, ensure_ascii=True) + "\n")
            count += 1
    return count


def export_pro_grpo_jsonl(trajectories: Sequence[SearchTrajectory], out_path: Path) -> int:
    """Export positive and negative verifier-rewarded step records as GRPO JSONL for Qwen3.5-4B."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    count = 0
    with out_path.open("w", encoding="utf-8") as fh:
        for traj in trajectories:
            for st in traj.steps:
                uid = hashlib.sha256(
                    f"{traj.problem_id}:{traj.strategy}:{st.eval_index}:{st.proof_body}".encode("utf-8")
                ).hexdigest()[:16]
                record = {
                    "uid": uid,
                    "problem_id": traj.problem_id,
                    "split": traj.split,
                    "domain": traj.domain,
                    "strategy": traj.strategy,
                    "eval_index": st.eval_index,
                    "depth": st.depth,
                    "strategy_tag": st.strategy_tag,
                    "verified": st.verification.verified,
                    "reward": st.verification.reward,
                    "error_kind": st.verification.error_kind.value,
                    "num_subgoals": st.verification.feedback.num_subgoals,
                    "goal_fingerprint": st.verification.feedback.goal_fingerprint,
                    "axioms_used": list(st.verification.axioms_used),
                    "cheat_reasons": list(st.verification.cheat_reasons),
                    "compile_ms": round(st.verification.compile_ms, 2),
                    "prompt": st.prompt_text,
                    "completion": st.source_code.strip(),
                }
                fh.write(json.dumps(record, ensure_ascii=True) + "\n")
                count += 1
    return count
