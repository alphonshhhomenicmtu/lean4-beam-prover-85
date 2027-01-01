"""Tests for the non-saturated 12-theorem hard Lean 4.36.0 challenge suite."""

from __future__ import annotations

import shutil
import pytest

from src.lean4_pro.hard_challenge_suite import build_hard_12_challenge_suite
from src.lean4_pro.theorem_suite import DOMAINS, build_85_theorem_suite
from src.lean4_pro.verifier import HardenedLean4Verifier, strict_anti_cheat_scan


def test_hard_12_suite_structure_and_disjointness():
    hard = build_hard_12_challenge_suite()
    base_ids = {s.problem_id for s in build_85_theorem_suite()}

    assert len(hard) == 12
    assert len({s.problem_id for s in hard}) == 12
    assert base_ids.isdisjoint({s.problem_id for s in hard})
    assert set(DOMAINS).issubset({s.domain for s in hard})
    assert all(s.split == "test" and s.difficulty == 3 for s in hard)


def test_hard_12_gold_proofs_pass_anti_cheat():
    for spec in build_hard_12_challenge_suite():
        kind, reasons = strict_anti_cheat_scan(spec.render_reference_source())
        assert kind is None and reasons == (), f"{spec.problem_id} flagged: {(kind, reasons)}"


@pytest.mark.skipif(shutil.which("lean") is None, reason="lean 4.36.0 binary not installed")
def test_hard_12_gold_proofs_kernel_verify_live():
    verifier = HardenedLean4Verifier(timeout_sec=20.0, require_axiom_audit=True)
    for spec in build_hard_12_challenge_suite():
        res = verifier.verify(
            spec.render_reference_source(),
            expected_preamble=spec.preamble,
            expected_theorem_header=spec.theorem_header,
        )
        assert res.verified, f"{spec.problem_id} failed: {res.error_kind}"
