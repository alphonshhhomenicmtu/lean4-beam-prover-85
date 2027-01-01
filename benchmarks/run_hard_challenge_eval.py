"""Reproducible evaluation script for the non-saturated 12-theorem hard Lean 4.36.0 suite."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from src.lean4_pro.hard_challenge_suite import build_hard_12_challenge_suite
from src.lean4_pro.search_engine import solve_batch_parallel
from src.lean4_pro.verifier import HardenedLean4Verifier


def main() -> None:
    parser = argparse.ArgumentParser(description="Evaluate the 12-theorem hard Lean 4.36.0 challenge suite.")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--json-out", type=Path, default=Path("benchmarks/lean4_pro_hard12_report.json"))
    args = parser.parse_args()

    suite = build_hard_12_challenge_suite()
    verifier = HardenedLean4Verifier(timeout_sec=20.0, require_axiom_audit=True)

    gold_audit = []
    for spec in suite:
        res = verifier.verify(
            spec.render_reference_source(),
            expected_preamble=spec.preamble,
            expected_theorem_header=spec.theorem_header,
        )
        if not res.verified:
            raise RuntimeError(f"Gold proof failed for {spec.problem_id}: {res.error_kind}")
        gold_audit.append(
            {
                "problem_id": spec.problem_id,
                "domain": spec.domain,
                "verified": res.verified,
                "axioms": list(res.axioms_used),
            }
        )

    strategies = {}
    for strategy, max_evals in [
        ("single_shot", 1),
        ("multiturn_repair", 4),
        ("beam_search", 4),
        ("beam_search", 8),
    ]:
        key = f"{strategy}_pass@{max_evals}"
        trajs = solve_batch_parallel(
            suite,
            verifier,
            strategy=strategy,
            max_evals=max_evals,
            outer_workers=args.workers,
        )
        solved = sum(1 for t in trajs if t.solved)
        strategies[key] = {
            "solved": solved,
            "total": len(suite),
            "solve_rate_pct": round(100.0 * solved / len(suite), 1),
            "per_problem": [
                {"problem_id": t.problem_id, "solved": t.solved, "evals": len(t.steps)}
                for t in trajs
            ],
        }
        print(f"{key:26s}: {solved}/{len(suite)} ({strategies[key]['solve_rate_pct']:.1f}%)")

    report = {
        "suite_name": "hard_12_challenge_init_only",
        "lean_version": "4.36.0",
        "proposer": "deterministic_heuristic_baseline (0 live LLM calls)",
        "n_theorems": len(suite),
        "gold_kernel_verified": len(gold_audit),
        "strategies": strategies,
        "gold_audit": gold_audit,
    }
    args.json_out.parent.mkdir(parents=True, exist_ok=True)
    args.json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {args.json_out}")


if __name__ == "__main__":
    main()
