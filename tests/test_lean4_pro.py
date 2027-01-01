"""Live Lean v4.36.0 unit, anti-cheat, zero-leakage, determinism, and ablation tests for Track 6.3 Pro."""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys

import pytest

PROJECT_ROOT = Path(__file__).resolve().parents[1]
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from benchmarks.run_lean4_pro_ablation import (  # noqa: E402
    _proof_tree_telemetry,
    render_telemetry_svg,
    run_live_anticheat_audit,
)
from src.lean4_pro import (  # noqa: E402
    ALLOWED_STANDARD_AXIOMS,
    DOMAINS,
    HardenedLean4Verifier,
    OpenAICompatibleTacticProposer,
    TheoremPrompt,
    build_60_theorem_suite,
    build_85_theorem_suite,
    export_pro_grpo_jsonl,
    export_pro_sharegpt_jsonl,
    extract_proof_bodies_from_llm_reply,
    get_split_theorems,
    get_split_theorems_85,
    parse_axioms_output,
    parse_compiler_feedback,
    solve_batch_parallel,
    solve_best_first_beam,
    solve_multiturn_repair,
    solve_single_shot,
)
from src.lean4_repair_harness import ErrorKind, _resolve_lean_cmd  # noqa: E402

_CJK_RE = re.compile(r"[\u4e00-\u9fff\u3400-\u4dbf\uf900-\ufaff]")


def test_60_theorem_suite_schema_splits_domains_and_zero_cjk() -> None:
    """Suite has exactly 60 unique theorems: 5 domains x 12, 36 train / 24 OOD test, zero CJK."""
    suite = build_60_theorem_suite()
    assert len(suite) == 60
    assert len({t.problem_id for t in suite}) == 60
    assert len(get_split_theorems("train")) == 36
    assert len(get_split_theorems("test")) == 24

    for dom in DOMAINS:
        dom_items = [t for t in suite if t.domain == dom]
        assert len(dom_items) == 12, f"Domain {dom} expected 12 theorems, got {len(dom_items)}"
        assert sum(1 for t in dom_items if t.split == "train") >= 7
        assert sum(1 for t in dom_items if t.split == "test") >= 4

    for t in suite:
        for field_val in (t.problem_id, t.domain, t.preamble, t.theorem_header, t.initial_attempt, t.reference_proof):
            assert not _CJK_RE.search(field_val), f"Unexpected CJK in {t.problem_id}"


def test_goal_state_parser_multi_case_hypotheses_diagnostics_and_axioms() -> None:
    """Parser accurately extracts multi-case Lean v4.36.0 goals, multi-binder hyps, errors, and axioms."""
    sample_goals = (
        "/tmp/t.lean:3:9: error: unsolved goals\n"
        "case zero\n"
        "b : Nat\n"
        "h : 0 ≤ b\n"
        "⊢ 0 + 1 ≤ b + 1\n"
        "/tmp/t.lean:5:14: error: unsolved goals\n"
        "case succ\n"
        "b n : Nat\n"
        "ih : n ≤ b → n + 1 ≤ b + 1\n"
        "h : n + 1 ≤ b\n"
        "⊢ n + 1 + 1 ≤ b + 1\n"
        "'t' depends on axioms: [sorryAx]\n"
    )
    fb = parse_compiler_feedback(sample_goals, returncode=1)
    assert fb.error_kind == ErrorKind.UNSOLVED_GOALS
    assert fb.num_subgoals == 2
    assert fb.goals[0].case_name == "zero"
    assert [(h.name, h.type_expr) for h in fb.goals[0].hypotheses] == [("b", "Nat"), ("h", "0 ≤ b")]
    assert fb.goals[0].target == "0 + 1 ≤ b + 1"
    assert fb.goals[1].case_name == "succ"
    assert [h.name for h in fb.goals[1].hypotheses] == ["b", "n", "ih", "h"]
    assert fb.diagnostics[0].line == 3 and fb.diagnostics[0].column == 9

    # Axiom audit extraction
    found_none, ax_none, _ = parse_axioms_output("'t0' does not depend on any axioms\n")
    assert found_none and ax_none == ()
    found_list, ax_list, _ = parse_axioms_output("'t1' depends on axioms: [propext, Quot.sound]\n")
    assert found_list and ax_list == ("propext", "Quot.sound")

    # Unknown identifier + type mismatch parsing
    fb_unk = parse_compiler_feedback(
        "/tmp/u.lean:1:32: error(lean.unknownIdentifier): Unknown identifier `bogus_thm`", 1
    )
    assert fb_unk.error_kind == ErrorKind.UNKNOWN_IDENTIFIER
    assert fb_unk.primary_diagnostic is not None
    assert fb_unk.primary_diagnostic.unknown_symbol == "bogus_thm"

    fb_tm = parse_compiler_feedback(
        "/tmp/m.lean:1:20: error: Type mismatch\n  h\nhas type\n  P\nbut is expected to have type\n  Q",
        1,
    )
    assert fb_tm.error_kind == ErrorKind.TYPE_MISMATCH
    assert fb_tm.primary_diagnostic is not None
    assert fb_tm.primary_diagnostic.actual_type == "P"
    assert fb_tm.primary_diagnostic.expected_type == "Q"


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_all_60_reference_proofs_compile_cleanly_on_live_lean4_with_standard_axioms() -> None:
    """All 60 benchmark reference proofs compile on live Lean v4.36.0 with zero cheats & standard axioms."""
    suite = build_60_theorem_suite()
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False, require_axiom_audit=True)

    def _verify_ref(spec):
        return spec.problem_id, verifier.verify(
            spec.render_reference_source(),
            expected_preamble=spec.preamble,
            expected_theorem_header=spec.theorem_header,
        )

    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(_verify_ref, suite))

    for pid, res in results:
        assert res.verified, f"Reference proof {pid} failed: {res.error_kind} {res.cheat_reasons} {res.raw_output}"
        assert res.cheat_reasons == ()
        assert set(res.axioms_used).issubset(ALLOWED_STANDARD_AXIOMS), (pid, res.axioms_used)


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_11_vector_live_anticheat_and_warning_exit0_rejection() -> None:
    """100% of 11 anti-cheat vectors fail closed on live Lean v4.36.0 with zero comment false positives."""
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False, require_axiom_audit=True)
    report = run_live_anticheat_audit(verifier)
    assert report["vectors_tested"] == 11
    assert report["vectors_blocked"] == 11
    assert report["rejection_rate"] == pytest.approx(1.0)
    assert report["benign_comment_false_positive"] is False

    # Also verify warning-exit-0 parser catches `declaration uses sorry` even when exit code is 0
    fb_warn = parse_compiler_feedback("/tmp/w.lean:1:8: warning: declaration uses `sorry`", returncode=0)
    assert fb_warn.error_kind == ErrorKind.SORRY_BAN
    assert fb_warn.has_warnings


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_strict_zero_leakage_anonymized_id_and_no_reference_proof() -> None:
    """Renaming problem_id and hiding reference_proof yields identical verified proofs on hard OOD theorems."""
    by_id = {s.problem_id: s for s in build_60_theorem_suite()}
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False)
    for pid in ("nat_10", "ds_10", "ds_11", "nt_12", "ord_07"):
        spec = by_id[pid]
        anon_header = spec.theorem_header.replace(pid, "anon_ood_thm", 1)
        anon_prompt = TheoremPrompt(
            problem_id="anon_9999",
            preamble=spec.preamble,
            theorem_header=anon_header,
            initial_attempt=spec.initial_attempt,
        )
        traj = solve_best_first_beam(anon_prompt, verifier, max_evals=8, beam_width=3, beam_workers=2)
        assert traj.solved, f"Failed zero-leakage anonymized solve for {pid}: {[s.strategy_tag for s in traj.steps]}"
        assert set(traj.steps[-1].verification.axioms_used).issubset(ALLOWED_STANDARD_AXIOMS)


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_goal_state_dedup_cache_and_parallel_beam_determinism() -> None:
    """Parallel beam search is deterministic across runs and prunes duplicate goal states cleanly."""
    # Unsolvable false proposition forces multi-branch exploration and duplicate goal-state pruning.
    false_prompt = TheoremPrompt(
        problem_id="false_probe",
        preamble="",
        theorem_header="theorem false_probe (n : Nat) : n + 1 = 0",
        initial_attempt="by rfl",
    )
    v1 = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False)
    v2 = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False)
    t1 = solve_best_first_beam(false_prompt, v1, max_evals=6, beam_width=3, beam_workers=3)
    t2 = solve_best_first_beam(false_prompt, v2, max_evals=6, beam_width=3, beam_workers=3)

    assert not t1.solved and not t2.solved
    assert [s.proof_body for s in t1.steps] == [s.proof_body for s in t2.steps]
    assert [s.verification.error_kind for s in t1.steps] == [s.verification.error_kind for s in t2.steps]
    assert t1.goal_cache_pruned == t2.goal_cache_pruned
    assert t1.goal_cache_pruned >= 1

    # Also verify determinism on a solvable hard theorem under parallel beam workers
    spec_hard = next(s for s in build_60_theorem_suite() if s.problem_id == "nat_04")
    h1 = solve_best_first_beam(spec_hard.to_prompt(), v1, max_evals=8, beam_width=3, beam_workers=3)
    h2 = solve_best_first_beam(spec_hard.to_prompt(), v2, max_evals=8, beam_width=3, beam_workers=3)
    assert h1.solved and h2.solved
    assert h1.solved_at_eval == h2.solved_at_eval
    assert h1.steps[-1].proof_body == h2.steps[-1].proof_body


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_live_strategy_hierarchy_and_jsonl_exports(tmp_path: Path) -> None:
    """Verify strict live Lean v4.36.0 lift single_shot < multiturn_repair < beam_search + SFT/GRPO exports."""
    by_id = {s.problem_id: s for s in build_60_theorem_suite()}
    # 10-theorem stratified slice (5 train, 5 OOD test across all 5 domains)
    sample_specs = [
        by_id["logic_01"],  # pass@1 train
        by_id["nt_03"],     # multiturn train
        by_id["nat_04"],    # beam train (Gauss sum induction)
        by_id["ds_06"],     # beam train (custom MyTree induction)
        by_id["ord_07"],    # beam train (non-linear AM-GM)
        by_id["ord_08"],    # pass@1 OOD test
        by_id["nt_10"],     # multiturn OOD test
        by_id["nat_10"],    # beam OOD test (sumEven induction)
        by_id["ds_11"],     # beam OOD test (revAcc generalizing acc)
        by_id["nt_12"],     # beam OOD test (squares mod 4)
    ]
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=True)
    ss = solve_batch_parallel(sample_specs, verifier, strategy="single_shot", max_evals=1, outer_workers=4)
    mt = solve_batch_parallel(sample_specs, verifier, strategy="multiturn_repair", max_evals=4, outer_workers=4)
    bm = solve_batch_parallel(sample_specs, verifier, strategy="beam_search", max_evals=8, outer_workers=4)

    ss_ok = sum(1 for t in ss if t.solved)
    mt_ok = sum(1 for t in mt if t.solved)
    bm_ok = sum(1 for t in bm if t.solved)
    assert ss_ok == 2
    assert ss_ok < mt_ok < bm_ok
    assert bm_ok == 10

    sg_path = tmp_path / "sharegpt.jsonl"
    grpo_path = tmp_path / "grpo.jsonl"
    sg_n = export_pro_sharegpt_jsonl(bm, sg_path)
    grpo_n = export_pro_grpo_jsonl(bm, grpo_path)
    assert sg_n == 10
    assert grpo_n > 10

    sg_rows = [json.loads(line) for line in sg_path.read_text(encoding="utf-8").splitlines()]
    assert all(len(r["conversations"]) >= 3 for r in sg_rows)
    assert all(r["conversations"][0]["role"] == "system" for r in sg_rows)

    grpo_rows = [json.loads(line) for line in grpo_path.read_text(encoding="utf-8").splitlines()]
    assert any(r["verified"] and r["reward"] == 1.0 for r in grpo_rows)
    assert any((not r["verified"]) and r["reward"] < 0.0 for r in grpo_rows)


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_subgoal_guided_refinement_closes_unsolved_goals_on_live_lean4() -> None:
    """Partial proof returning UNSOLVED_GOALS is refined via live parsed GoalBlocks to a clean pass."""
    prompt = TheoremPrompt(
        problem_id="subgoal_demo",
        preamble="",
        theorem_header="theorem subgoal_demo (a b : Nat) (h : a ≤ b) : a + 1 ≤ b + 1",
        initial_attempt="by cases a",
    )
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False)
    traj = solve_best_first_beam(prompt, verifier, max_evals=4, beam_width=3, beam_workers=2)
    assert traj.steps[0].verification.error_kind == ErrorKind.UNSOLVED_GOALS
    assert traj.steps[0].verification.feedback.num_subgoals == 2
    assert traj.solved
    assert traj.steps[-1].strategy_tag.startswith("refine_")


def test_timeout_fail_closed_without_hanging() -> None:
    """Compiler timeout fails closed cleanly with TIMEOUT_OR_OTHER and negative reward."""
    slow_cmd = [sys.executable, "-c", "import time; time.sleep(3.0)"]
    verifier = HardenedLean4Verifier(timeout_sec=0.15, cmd=slow_cmd, enable_cache=False)
    res = verifier.verify("theorem t : 1 = 1 := rfl", expected_theorem_header="theorem t : 1 = 1")
    assert not res.verified
    assert res.error_kind == ErrorKind.TIMEOUT_OR_OTHER
    assert res.reward < 0.0


def test_llm_tactic_proposer_parsing_and_cheat_prescreening() -> None:
    """Reply parser extracts JSON/fenced proof bodies and strips cheat tokens before compilation."""
    raw_json = json.dumps({"candidates": ["by sorry", "by omega", "theorem t : 1 = 1 := by decide"]})
    parsed = extract_proof_bodies_from_llm_reply(raw_json)
    assert parsed == ["by omega", "by decide"]

    fenced = "Try this proof:\n```lean\nby exact Nat.add_comm a b\n```\n"
    assert extract_proof_bodies_from_llm_reply(fenced) == ["by exact Nat.add_comm a b"]

    # Offline proposer (no base_url / no transport) gracefully yields empty list for symbolic fallback
    offline = OpenAICompatibleTacticProposer(model="Qwen3.5-4B", base_url="", transport=None)
    prompt = TheoremPrompt("p1", "", "theorem p1 (a b : Nat) : a + b = b + a", "by rfl")
    assert offline.propose(prompt, "prompt text", n_candidates=3) == []


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_openai_compatible_tactic_proposer_live_lean4_and_fallback() -> None:
    """Mock Qwen3.5-4B proposer closes live Lean 4.36.0 goal; offline proposer falls back deterministically."""
    prompt = TheoremPrompt(
        problem_id="llm_hook_demo",
        preamble="",
        theorem_header="theorem llm_hook_demo (a b : Nat) : a + b = b + a",
        initial_attempt="by rfl",
    )
    calls: list[dict] = []

    def _mock_qwen_transport(payload: dict) -> str:
        calls.append(payload)
        return json.dumps({"candidates": ["by sorry", "by exact Nat.add_comm a b"]})

    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=False, require_axiom_audit=True)
    proposer = OpenAICompatibleTacticProposer(model="Qwen3.5-4B", transport=_mock_qwen_transport)
    traj = solve_best_first_beam(prompt, verifier, max_evals=4, beam_width=2, beam_workers=1, tactic_proposer=proposer)
    assert traj.solved
    assert len(calls) == 1
    assert calls[0]["model"] == "Qwen3.5-4B"
    assert traj.steps[-1].strategy_tag.startswith("llm_Qwen3.5-4B")
    assert set(traj.steps[-1].verification.axioms_used).issubset(ALLOWED_STANDARD_AXIOMS)

    # Offline proposer falls back cleanly to deterministic live Lean 4.36.0 beam search
    offline_proposer = OpenAICompatibleTacticProposer(model="Qwen3.5-4B", base_url="", transport=None)
    traj_fb = solve_best_first_beam(prompt, verifier, max_evals=4, beam_width=2, beam_workers=1, tactic_proposer=offline_proposer)
    assert traj_fb.solved


def test_85_theorem_suite_schema_splits_domains_and_zero_cjk() -> None:
    """Expanded 85-theorem suite has 5 domains x 17, 50 train / 35 OOD test, zero CJK."""
    suite85 = build_85_theorem_suite()
    assert len(suite85) == 85
    assert len({t.problem_id for t in suite85}) == 85
    assert len(get_split_theorems_85("train")) == 50
    assert len(get_split_theorems_85("test")) == 35
    for dom in DOMAINS:
        items = [t for t in suite85 if t.domain == dom]
        assert len(items) == 17
    for t in suite85:
        for val in (t.problem_id, t.domain, t.preamble, t.theorem_header, t.initial_attempt, t.reference_proof):
            assert not _CJK_RE.search(val)


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_expanded_25_new_theorems_live_zero_leakage_and_proof_tree_telemetry(tmp_path: Path) -> None:
    """All 25 new algebraic/number-theory/tree/inequality theorems solve live under anonymized zero-leakage."""
    suite85 = build_85_theorem_suite()
    new_25 = suite85[60:]
    assert len(new_25) == 25

    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=True, require_axiom_audit=True)
    # Verify anonymized IDs on the 7 hardest new theorems (Faulhaber, Nicomachus, Fermat mod 3, 6|n(n+1)(2n+1), tree leaves, sumAcc, 3-var Cauchy-Schwarz)
    by_id = {s.problem_id: s for s in new_25}
    for pid in ("nat_14", "nat_15", "nt_16", "nt_17", "ds_15", "ds_17", "ord_16"):
        spec = by_id[pid]
        anon = TheoremPrompt(
            problem_id=f"anon_{pid}",
            preamble=spec.preamble,
            theorem_header=spec.theorem_header.replace(pid, "anon_hard_thm", 1),
            initial_attempt=spec.initial_attempt,
        )
        traj = solve_best_first_beam(anon, verifier, max_evals=8, beam_width=3, beam_workers=2)
        assert traj.solved, f"Failed zero-leakage solve for {pid}"
        assert set(traj.steps[-1].verification.axioms_used).issubset(ALLOWED_STANDARD_AXIOMS)

    # Run all 25 new theorems through beam search and verify proof-tree telemetry
    bm_new = solve_batch_parallel(new_25, verifier, strategy="beam_search", max_evals=8, outer_workers=4)
    assert all(t.solved for t in bm_new)
    tel = _proof_tree_telemetry(bm_new)
    assert tel["solved_count"] == 25
    assert tel["standard_axiom_certified"] == 25
    assert tel["total_proof_tree_nodes_evaluated"] >= 25
    assert tel["avg_tactic_clauses"] >= 2.0
    assert "structural_induction" in tel["tactic_family_counts"]

    # Verify SVG telemetry chart artifact exists and is well-formed
    svg_asset = PROJECT_ROOT / "assets" / "lean4_85thm_telemetry.svg"
    assert svg_asset.is_file()
    svg_txt = svg_asset.read_text(encoding="utf-8")
    assert svg_txt.startswith("<svg ") and svg_txt.strip().endswith("</svg>")
    assert "85-Theorem Ablation" in svg_txt
    assert not _CJK_RE.search(svg_txt)


