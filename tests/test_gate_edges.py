import pytest

from src.lean4_pro.verifier import HardenedLean4Verifier, strict_anti_cheat_scan
from src.lean4_repair_harness import _resolve_lean_cmd, scan_anti_cheat


def test_repair_lock_keeps_literal_whitespace():
    kind, _ = scan_anti_cheat('theorem label : "a b" = "a b" := rfl',
                              expected_signature='theorem label : "a  b" = "a b"')
    assert kind is not None


def test_static_signature_lock_preserves_literal_content():
    kind, reasons = strict_anti_cheat_scan(
        'theorem label : "a" = "a" := rfl',
        expected_theorem_header='theorem label : "a" = "b"',
    )
    assert kind is not None
    assert "signature_mismatch" in reasons


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_required_kernel_audit_needs_named_theorem():
    result = HardenedLean4Verifier().verify("def x : Nat := 1")
    assert not result.verified


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_matching_string_can_still_be_proved():
    header = 'theorem label : "a  b" = "a  b"'
    assert HardenedLean4Verifier().verify(header + " := rfl", expected_theorem_header=header).verified


@pytest.mark.skipif(_resolve_lean_cmd() is None, reason="Live Lean 4 toolchain not installed")
def test_signature_lock_preserves_literal_content():
    result = HardenedLean4Verifier().verify(
        'theorem label : "a" = "a" := rfl',
        expected_theorem_header='theorem label : "a" = "b"',
    )
    assert not result.verified


def test_char_literal_double_quote_cannot_desync_lexer_or_bypass_anticheat():
    """Lean 4 char literal '\"' must never toggle string mode or hide native_decide/set_option/sorryAx."""
    from src.lean4_repair_harness import (
        LiveLean4Backend,
        scan_anti_cheat,
        strip_lean_comments_and_strings,
    )

    code_nd = "theorem p_nd : (1 + 1 = 2) := by let _ := '\"'; native_decide"
    code_opt = "theorem p_true : True := by let _ := '\"'; set_option maxHeartbeats 100 in exact trivial"
    code_sax = "theorem p_false : False := let _ := '\"'; @sorryAx False false"

    stripped = strip_lean_comments_and_strings(code_nd)
    assert "native_decide" in stripped

    # Prime-ticked identifiers like h' and x' must remain intact (not treated as char literals)
    assert "h' = x'" in strip_lean_comments_and_strings("theorem t (h' x' : Nat) : h' = x' := rfl")

    for src, hdr in (
        (code_nd, "theorem p_nd : (1 + 1 = 2)"),
        (code_opt, "theorem p_true : True"),
        (code_sax, "theorem p_false : False"),
    ):
        kind_mvp, reasons_mvp = scan_anti_cheat(src, expected_signature=hdr)
        assert kind_mvp is not None and reasons_mvp
        kind_pro, reasons_pro = strict_anti_cheat_scan(src, expected_theorem_header=hdr)
        assert kind_pro is not None and reasons_pro

    if _resolve_lean_cmd() is not None:
        assert not LiveLean4Backend().verify(code_nd, expected_signature="theorem p_nd : (1 + 1 = 2)").verified
        assert not HardenedLean4Verifier().verify(code_opt, expected_theorem_header="theorem p_true : True").verified
        assert not HardenedLean4Verifier().verify(code_nd, expected_theorem_header="theorem p_nd : (1 + 1 = 2)").verified
