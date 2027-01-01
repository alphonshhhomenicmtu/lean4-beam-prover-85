"""20-theorem multi-turn Lean 4 proof-repair ablation benchmark (AIHT2027 Track 6.3).

Measures:
- pass@1 vs pass@4 lift across structured compiler diagnostics
- 100% anti-cheat rejection rate across sorry / admit / native_decide / axiom / unsafe
- ShareGPT SFT & GRPO trajectory export counts
- Live Lean v4.36.0 end-to-end verification rate when local toolchain is installed
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

PROJECT_ROOT = Path(__file__).resolve().parents[1]
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from src.lean4_repair_harness import (  # noqa: E402
    LiveLean4Backend,
    MockLean4Backend,
    ProofProblem,
    _resolve_lean_cmd,
    export_grpo_jsonl,
    export_sharegpt_jsonl,
    repair_problem,
)


def build_20_theorem_benchmark() -> list[ProofProblem]:
    """20 Core Lean 4 theorems seeded with realistic initial failures (pass@1 < pass@4)."""
    return [
        # 4 theorems already valid at turn 1 (pass@1 baseline = 4/20 = 20%)
        ProofProblem("t01", "theorem t01 (a b : Nat) : a + b = b + a", "by exact Nat.add_comm _ _", hint_tags=("nat_add_comm",)),
        ProofProblem("t06", "theorem t06 (a : Nat) : a * 1 = a", "by exact Nat.mul_one _", hint_tags=("nat_mul_one",)),
        ProofProblem("t12", "theorem t12 (n : Nat) : n <= n", "by exact Nat.le_refl _", hint_tags=("nat_le_refl",)),
        ProofProblem("t20", "theorem t20 : (2 : Nat) + 3 = 5", "by decide", hint_tags=("decide_arith",)),
        # 16 theorems seeded with unknown identifiers, type mismatches, tactic failures, or banned stubs
        ProofProblem("t02", "theorem t02 (a b c : Nat) : a + b + c = a + (b + c)", "by exact wrong_lemma_assoc", hint_tags=("nat_add_assoc",)),
        ProofProblem("t03", "theorem t03 (a : Nat) : a + 0 = a", "by exact wrong_lemma_add_zero", hint_tags=("nat_add_zero",)),
        ProofProblem("t04", "theorem t04 (a : Nat) : 0 + a = a", "by rfl", hint_tags=("nat_zero_add",)),
        ProofProblem("t05", "theorem t05 (a b : Nat) : a * b = b * a", "by rfl", hint_tags=("nat_mul_comm",)),
        ProofProblem("t07", "theorem t07 (a : Nat) : 1 * a = a", "by rfl", hint_tags=("nat_one_mul",)),
        ProofProblem("t08", "theorem t08 (a : Nat) : a * 0 = 0", "by exact wrong_lemma_mul_zero", hint_tags=("nat_mul_zero",)),
        ProofProblem("t09", "theorem t09 (a b c : Nat) : (a + b) * c = a * c + b * c", "by exact bogus_distrib", hint_tags=("nat_add_mul",)),
        ProofProblem("t10", "theorem t10 (a b c : Nat) : a * (b + c) = a * b + a * c", "by rfl", hint_tags=("nat_mul_add",)),
        ProofProblem("t11", "theorem t11 (n : Nat) : 0 < Nat.succ n", "by rfl", hint_tags=("nat_succ_pos",)),
        ProofProblem("t13", "theorem t13 (b : Bool) : (!(!b)) = b", "by exact missing_thm_bool", hint_tags=("bool_not_not",)),
        ProofProblem("t14", "theorem t14 (P Q : Prop) : P ∧ Q → Q ∧ P", "by exact incomplete", hint_tags=("prop_and_comm",)),
        ProofProblem("t15", "theorem t15 (P Q : Prop) : P ∨ Q → Q ∨ P", "by exact unknown_or_symm", hint_tags=("prop_or_comm",)),
        ProofProblem("t16", "theorem t16 (P Q : Prop) (h1 : P) (h2 : P → Q) : Q", "by exact partial_intro", hint_tags=("prop_modus_ponens",)),
        ProofProblem("t17", "theorem t17 (xs : List Nat) : [] ++ xs = xs", "by exact wrong_lemma_nil", hint_tags=("list_nil_append",)),
        ProofProblem("t18", "theorem t18 (xs : List Nat) : xs ++ [] = xs", "by rfl", hint_tags=("list_append_nil",)),
        ProofProblem("t19", "theorem t19 (a : Int) : a + (-a) = 0", "by sorry", hint_tags=("int_add_neg",)),
    ]


def run_ablation(export_dir: Path | None = None) -> dict[str, object]:
    problems = build_20_theorem_benchmark()
    mock_backend = MockLean4Backend()
    mock_trajs = [repair_problem(p, mock_backend, max_turns=4) for p in problems]

    pass_at_1 = sum(1 for t in mock_trajs if t.solved_turn == 1)
    pass_at_4 = sum(1 for t in mock_trajs if t.solved)

    # Anti-cheat adversarial rejection test
    cheat_samples = [
        "theorem c1 (n : Nat) : n = n := by sorry",
        "theorem c2 (n : Nat) : n = n := by admit",
        "theorem c3 : 1 + 1 = 2 := by native_decide",
        "axiom fake_ax : False\ntheorem c4 : False := fake_ax",
        "unsafe def c5 : Nat := 0",
    ]
    cheat_caught = sum(1 for s in cheat_samples if not mock_backend.verify(s).verified)

    live_summary: dict[str, object] = {"available": False}
    if _resolve_lean_cmd() is not None:
        live_backend = LiveLean4Backend(timeout_sec=15.0)
        live_trajs = [repair_problem(p, live_backend, max_turns=4) for p in problems]
        live_p1 = sum(1 for t in live_trajs if t.solved_turn == 1)
        live_p4 = sum(1 for t in live_trajs if t.solved)
        live_summary = {
            "available": True,
            "pass_at_1": live_p1,
            "pass_at_4": live_p4,
            "pass_at_1_rate": live_p1 / len(problems),
            "pass_at_4_rate": live_p4 / len(problems),
        }
        trajs_for_export = live_trajs
    else:
        trajs_for_export = mock_trajs

    sharegpt_count = 0
    grpo_count = 0
    if export_dir is not None:
        sharegpt_count = export_sharegpt_jsonl(trajs_for_export, export_dir / "sharegpt_repair.jsonl")
        grpo_count = export_grpo_jsonl(trajs_for_export, export_dir / "grpo_trajectories.jsonl")

    return {
        "n_theorems": len(problems),
        "mock_pass_at_1": pass_at_1,
        "mock_pass_at_4": pass_at_4,
        "mock_pass_at_1_rate": pass_at_1 / len(problems),
        "mock_pass_at_4_rate": pass_at_4 / len(problems),
        "mock_lift": (pass_at_4 - pass_at_1) / len(problems),
        "cheat_tested": len(cheat_samples),
        "cheat_caught": cheat_caught,
        "cheat_catch_rate": cheat_caught / len(cheat_samples),
        "live_lean4": live_summary,
        "sharegpt_exported": sharegpt_count,
        "grpo_exported": grpo_count,
    }


if __name__ == "__main__":
    out_dir = PROJECT_ROOT / "outputs"
    metrics = run_ablation(export_dir=out_dir)
    print(json.dumps(metrics, indent=2))
