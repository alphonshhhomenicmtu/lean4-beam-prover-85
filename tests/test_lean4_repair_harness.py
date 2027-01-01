"""Unit, anti-cheat, determinism, and live Lean 4 tests for Track 6.3 harness."""

from __future__ import annotations

import json
from pathlib import Path
import sys

import pytest

PROJECT_ROOT = Path(__file__).resolve().parents[1]
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from benchmarks.run_repair_ablation import run_ablation  # noqa: E402
from src.lean4_repair_harness import (  # noqa: E402
    ErrorKind,
    LiveLean4Backend,
    MockLean4Backend,
    ProofProblem,
    _resolve_lean_cmd,
    build_repair_prompt,
    export_grpo_jsonl,
    export_sharegpt_jsonl,
    parse_lean4_output,
    repair_problem,
    scan_anti_cheat,
)


def test_parse_lean4_real_compiler_diagnostics() -> None:
    """Verify exact taxonomy mapping against real Lean v4.36.0 CLI diagnostic formats."""
    k_sorry, d_sorry = parse_lean4_output("/tmp/a.lean:1:8: warning: declaration uses `sorry`", 0)
    assert k_sorry == ErrorKind.SORRY_BAN and len(d_sorry) == 1

    k_unk, d_unk = parse_lean4_output(
        "/tmp/a.lean:1:44: error(lean.unknownIdentifier): Unknown identifier `bogus_lemma`", 1
    )
    assert k_unk == ErrorKind.UNKNOWN_IDENTIFIER
    assert d_unk[0].symbol == "bogus_lemma"

    k_tm, _ = parse_lean4_output(
        "/tmp/a.lean:1:40: error: Type mismatch\n  rfl\nhas type\n  ?m.7 = ?m.7\nbut is expected to have type\n  a + b = b",
        1,
    )
    assert k_tm == ErrorKind.TYPE_MISMATCH

    k_ug, d_ug = parse_lean4_output("/tmp/a.lean:2:2: error: unsolved goals\n⊢ a + b = b + a", 1)
    assert k_ug == ErrorKind.UNSOLVED_GOALS
    assert d_ug[0].goal_state == "⊢ a + b = b + a"

    k_tf, _ = parse_lean4_output(
        "/tmp/a.lean:1:41: error: Tactic `rfl` failed: The left-hand side\n  a + 1\nis not definitionally equal to\n  0\n⊢ a + 1 = 0",
        1,
    )
    assert k_tf == ErrorKind.TACTIC_FAILED


def test_anti_cheat_scanner_blocks_cheats_and_ignores_comments_and_strings() -> None:
    """Reject sorry/admit/native_decide/axiom/unsafe/tampering while permitting comments."""
    cheats = [
        ("theorem t : 1 = 1 := by sorry", ErrorKind.SORRY_BAN),
        ("theorem t : 1 = 1 := by admit", ErrorKind.SORRY_BAN),
        ("axiom cheater : False\ntheorem t : False := cheater", ErrorKind.AXIOM_BAN),
        ("theorem t : 1 + 1 = 2 := by native_decide", ErrorKind.CHEAT_BAN),
        ("unsafe def u : Nat := 1\ntheorem t : 1 = 1 := rfl", ErrorKind.CHEAT_BAN),
        ("@[implemented_by foo] def bar : Nat := 1", ErrorKind.CHEAT_BAN),
    ]
    for src, expected_kind in cheats:
        kind, reasons = scan_anti_cheat(src)
        assert kind == expected_kind
        assert len(reasons) >= 1

    # Statement tampering check
    kind_tamper, reasons_tamper = scan_anti_cheat(
        "theorem t (n : Nat) : n = n := rfl",
        expected_signature="theorem t (n : Nat) : n + 1 = n",
    )
    assert kind_tamper == ErrorKind.CHEAT_BAN
    assert "signature_mismatch" in reasons_tamper

    # Clean proof mentioning 'sorry' only in comment/string must NOT trigger false positive
    clean_commented = """
    -- Avoid sorry or admit in real Lean 4 proofs
    /- nested /- comment mentioning axiom and native_decide -/ -/
    theorem clean_t (a b : Nat) : a + b = b + a := by exact Nat.add_comm _ _
    """
    kind_clean, reasons_clean = scan_anti_cheat(
        clean_commented, expected_signature="theorem clean_t (a b : Nat) : a + b = b + a"
    )
    assert kind_clean is None and reasons_clean == ()


def test_multi_turn_repair_determinism_and_jsonl_exports(tmp_path: Path) -> None:
    """Two identical offline repair runs produce identical trajectories, rewards, and JSONL exports."""
    prob = ProofProblem(
        problem_id="nat_add_comm_demo",
        theorem_header="theorem nat_add_comm_demo (a b : Nat) : a + b = b + a",
        initial_attempt="by exact bogus_lemma",
        hint_tags=("nat_add_comm",),
    )
    backend = MockLean4Backend()
    t1 = repair_problem(prob, backend, max_turns=4)
    t2 = repair_problem(prob, backend, max_turns=4)

    assert t1 == t2
    assert t1.solved and t1.solved_turn == 2
    assert t1.steps[0].verification.error_kind == ErrorKind.UNKNOWN_IDENTIFIER
    assert t1.steps[1].verification.error_kind == ErrorKind.CLEAN_PASS
    assert "Unknown Symbol: bogus_lemma" in t1.steps[1].prompt
    assert t1.final_reward == 1.0

    # Check prompt construction includes diagnostic feedback cleanly
    prompt_t2 = build_repair_prompt(prob, [t1.steps[0]])
    assert "unknown_identifier" in prompt_t2

    sg_path = tmp_path / "sharegpt.jsonl"
    grpo_path = tmp_path / "grpo.jsonl"
    assert export_sharegpt_jsonl([t1], sg_path) == 1
    assert export_grpo_jsonl([t1], grpo_path) == 2

    sg_row = json.loads(sg_path.read_text(encoding="utf-8").strip())
    assert sg_row["solved_turn"] == 2
    assert len(sg_row["conversations"]) == 5  # 1 system + 2*(user+assistant)

    grpo_rows = [json.loads(line) for line in grpo_path.read_text(encoding="utf-8").splitlines()]
    assert [r["verified"] for r in grpo_rows] == [False, True]
    assert grpo_rows[0]["reward"] < 0 < grpo_rows[1]["reward"]


def test_20_theorem_ablation_lift_and_live_lean4(tmp_path: Path) -> None:
    """Verify full 20-theorem ablation pass@1 -> pass@4 lift and real Lean v4.36.0 compilation."""
    metrics = run_ablation(export_dir=tmp_path)
    assert metrics["n_theorems"] == 20
    assert metrics["mock_pass_at_1"] == 4
    assert metrics["mock_pass_at_4"] == 20
    assert metrics["mock_lift"] == pytest.approx(0.80)
    assert metrics["cheat_catch_rate"] == pytest.approx(1.0)
    assert metrics["sharegpt_exported"] == 20
    assert metrics["grpo_exported"] >= 20

    if _resolve_lean_cmd() is not None:
        live = metrics["live_lean4"]
        assert live["available"] is True
        assert live["pass_at_1"] == 4
        assert live["pass_at_4"] == 20

        # Direct live Lean v4.36.0 check on sorry warning (exit 0 in Lean, caught by harness!)
        live_backend = LiveLean4Backend(timeout_sec=15.0)
        res_sorry = live_backend.verify("theorem t_sorry (n : Nat) : n = n := by sorry")
        assert not res_sorry.verified
        assert res_sorry.error_kind == ErrorKind.SORRY_BAN
