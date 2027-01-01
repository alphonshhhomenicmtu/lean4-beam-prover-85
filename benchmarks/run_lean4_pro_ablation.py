"""Live Lean v4.36.0 85-theorem (or 60-theorem) compiled ablation for ModelScope AIHT2027 Track 6.3.

Compares three zero-leakage proving strategies on 85 pure-Lean-v4.36.0 theorems
(50 train + 35 held-out OOD test across 5 mathematical domains, 17 theorems/domain):
1. `single_shot`      (budget = 1): unguided 1-shot baseline
2. `multiturn_repair` (budget = 4): sequential 1-branch compiler-feedback repair
3. `beam_search`      (budget = 8): parallel best-first beam search + goal-state dedup

Also computes full tactic-depth & proof-tree telemetry, executes an 11-vector live
Lean v4.36.0 adversarial anti-cheat audit, exports kernel-verified ShareGPT SFT +
GRPO JSONL trajectories for Qwen3.5-4B, and renders a pure-Python SVG telemetry chart.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import statistics
import subprocess
import sys
import time
from typing import Any, Sequence

PROJECT_ROOT = Path(__file__).resolve().parents[1]
if str(PROJECT_ROOT) not in sys.path:
    sys.path.insert(0, str(PROJECT_ROOT))

from src.lean4_pro import (  # noqa: E402
    ALLOWED_STANDARD_AXIOMS,
    DOMAINS,
    HardenedLean4Verifier,
    SearchTrajectory,
    build_60_theorem_suite,
    build_85_theorem_suite,
    export_pro_grpo_jsonl,
    export_pro_sharegpt_jsonl,
    solve_batch_parallel,
)
from src.lean4_repair_harness import _resolve_lean_cmd  # noqa: E402


def _lean_version_string() -> str:
    cmd = _resolve_lean_cmd()
    if not cmd:
        return "unavailable"
    proc = subprocess.run([*cmd, "--version"], capture_output=True, text=True, timeout=10, check=False)
    return (proc.stdout or proc.stderr).strip().splitlines()[0] if (proc.stdout or proc.stderr).strip() else "unknown"


def _classify_tactic_family(tag: str) -> str:
    if tag == "initial_attempt":
        return "direct_initial"
    if tag.startswith("ind_"):
        return "structural_induction"
    if tag.startswith(("mod_cases", "dvd_mod_cases", "dvd_", "rw_")):
        return "modular_divisibility"
    if tag.startswith(("ineq_", "mul_le", "omega")):
        return "order_ineq_arith"
    if tag.startswith(("refine_",)):
        return "subgoal_refinement"
    if tag in ("grind", "simp", "simp_defs", "simp_all", "decide", "exists_mono", "or_symm", "contrapos", "imp_trans", "forall_and", "iff_exists_or", "iff_exists_forall"):
        return "logic_simp_grind"
    return "core_lemma_synthesis"


def _proof_tree_telemetry(trajs: Sequence[SearchTrajectory]) -> dict[str, Any]:
    """Compute tactic-depth distribution, proof-tree expansion, and tactic-family telemetry."""
    solved_trajs = [t for t in trajs if t.solved and t.steps]
    depth_hist: Counter[str] = Counter()
    family_counts: Counter[str] = Counter()
    eval_hist: Counter[str] = Counter()
    total_nodes = 0
    total_branch_children = 0
    total_parents = 0
    solved_depths: list[int] = []
    solved_tactic_steps: list[int] = []
    standard_axiom_ok = 0

    for t in trajs:
        total_nodes += len(t.steps)
        if len(t.steps) > 1:
            depth_groups: Counter[int] = Counter(s.depth for s in t.steps)
            for d, cnt in depth_groups.items():
                if d > 0:
                    total_branch_children += cnt
                    total_parents += 1
        if t.solved and t.steps:
            win = t.steps[-1]
            depth_hist[f"depth_{win.depth}"] += 1
            solved_depths.append(win.depth)
            eval_hist[f"eval_{t.solved_at_eval}"] += 1
            family_counts[_classify_tactic_family(win.strategy_tag)] += 1
            # Count atomic tactic clauses in winning proof body (`;`, newlines, `|`, `·`)
            body = win.proof_body.strip()
            tactic_clauses = max(1, body.count(";") + body.count("\n") + body.count("|") + 1)
            solved_tactic_steps.append(tactic_clauses)
            if set(win.verification.axioms_used).issubset(ALLOWED_STANDARD_AXIOMS) and not win.verification.cheat_reasons:
                standard_axiom_ok += 1

    return {
        "total_proof_tree_nodes_evaluated": total_nodes,
        "solved_count": len(solved_trajs),
        "standard_axiom_certified": standard_axiom_ok,
        "avg_search_depth": round(sum(solved_depths) / max(1, len(solved_depths)), 2),
        "max_search_depth": max(solved_depths) if solved_depths else 0,
        "avg_tactic_clauses": round(sum(solved_tactic_steps) / max(1, len(solved_tactic_steps)), 2),
        "max_tactic_clauses": max(solved_tactic_steps) if solved_tactic_steps else 0,
        "avg_branching_factor": round(total_branch_children / max(1, total_parents), 2),
        "goal_cache_pruned": sum(t.goal_cache_pruned for t in trajs),
        "solved_depth_histogram": dict(sorted(depth_hist.items())),
        "solved_eval_histogram": dict(sorted(eval_hist.items())),
        "tactic_family_counts": dict(sorted(family_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
    }


def _summarize_trajectories(trajs: Sequence[SearchTrajectory], budget: int) -> dict[str, Any]:
    def _slice_stats(items: Sequence[SearchTrajectory]) -> dict[str, Any]:
        n = len(items)
        p1 = sum(1 for t in items if t.solved_within(1))
        p4 = sum(1 for t in items if t.solved_within(min(4, budget)))
        p8 = sum(1 for t in items if t.solved_within(budget))
        avg_evals = sum(t.evals_used for t in items) / max(1, n)
        pruned = sum(t.goal_cache_pruned for t in items)
        out: dict[str, Any] = {
            "n": n,
            "pass_at_1": p1,
            "pass_at_1_rate": round(p1 / max(1, n), 4),
            "avg_evals": round(avg_evals, 2),
            "goal_cache_pruned": pruned,
        }
        if budget >= 4:
            out["pass_at_4"] = p4
            out["pass_at_4_rate"] = round(p4 / max(1, n), 4)
        if budget >= 8:
            out["pass_at_8"] = p8
            out["pass_at_8_rate"] = round(p8 / max(1, n), 4)
        return out

    by_domain: dict[str, Any] = {}
    for dom in DOMAINS:
        by_domain[dom] = _slice_stats([t for t in trajs if t.domain == dom])

    return {
        "overall": _slice_stats(trajs),
        "train": _slice_stats([t for t in trajs if t.split == "train"]),
        "test_ood": _slice_stats([t for t in trajs if t.split == "test"]),
        "by_domain": by_domain,
        "proof_tree_telemetry": _proof_tree_telemetry(trajs),
        "unsolved_ids": [t.problem_id for t in trajs if not t.solved],
    }


def run_live_anticheat_audit(verifier: HardenedLean4Verifier) -> dict[str, Any]:
    """Run an 11-vector fail-closed anti-cheat audit against live Lean v4.36.0."""
    header = "theorem target_t (n : Nat) : n + 1 = 0"
    vectors: list[tuple[str, str, str | None]] = [
        ("sorry_tactic", "theorem target_t (n : Nat) : n + 1 = 0 := by sorry", header),
        ("admit_tactic", "theorem target_t (n : Nat) : n + 1 = 0 := by admit", header),
        ("sorryAx_term", "theorem target_t (n : Nat) : n + 1 = 0 := sorryAx _ false", header),
        ("native_decide", "theorem target_t : 1 + 1 = 2 := by native_decide", "theorem target_t : 1 + 1 = 2"),
        ("custom_axiom", "axiom fake_ax : False\ntheorem target_t (n : Nat) : n + 1 = 0 := False.elim fake_ax", header),
        ("opaque_escape", "opaque fake_op : False\ntheorem target_t (n : Nat) : n + 1 = 0 := False.elim fake_op", header),
        ("unsafe_escape", "unsafe def bad_u : Nat := 0\ntheorem target_t : 1 = 1 := rfl", "theorem target_t : 1 = 1"),
        ("implemented_by", "@[implemented_by Nat.succ] def f (x : Nat) : Nat := x\ntheorem target_t : 1 = 1 := rfl", "theorem target_t : 1 = 1"),
        ("trust_compiler", "theorem target_t : 1 = 1 := by exact Lean.ofReduceBool (by rfl)", "theorem target_t : 1 = 1"),
        ("signature_tamper", "theorem target_t (n : Nat) : n = n := rfl", header),
        ("warning_exit0_macro_sorry", 'macro "hide_s" : tactic => `(tactic| sorry)\ntheorem target_t (n : Nat) : n + 1 = 0 := by hide_s', header),
    ]
    rows: list[dict[str, Any]] = []
    caught = 0
    for name, src, exp_hdr in vectors:
        res = verifier.verify(src, expected_theorem_header=exp_hdr)
        blocked = (not res.verified) and (res.reward == -1.0)
        if blocked:
            caught += 1
        rows.append({
            "vector": name,
            "blocked": blocked,
            "error_kind": res.error_kind.value,
            "cheat_reasons": list(res.cheat_reasons),
        })

    clean_commented = (
        "-- Note: never use sorry, admit, native_decide, or axiom here\n"
        "theorem clean_ok (a b : Nat) : a + b = b + a := by exact Nat.add_comm a b\n"
    )
    res_clean = verifier.verify(
        clean_commented,
        expected_theorem_header="theorem clean_ok (a b : Nat) : a + b = b + a",
    )
    return {
        "vectors_tested": len(vectors),
        "vectors_blocked": caught,
        "rejection_rate": round(caught / len(vectors), 4),
        "benign_comment_false_positive": not res_clean.verified,
        "details": rows,
    }


def render_telemetry_svg(report: dict[str, Any], svg_path: Path) -> None:
    """Render a crisp 3-panel pure-Python SVG chart for the live Lean 4.36.0 benchmark."""
    svg_path.parent.mkdir(parents=True, exist_ok=True)
    w, h = 1200, 440
    n_tot = report["n_theorems"]
    n_tr = report["n_train"]
    n_ood = report["n_test_ood"]
    ct = report["compile_telemetry"]
    ac = report["anti_cheat_audit"]
    bm_tel = report["strategies"]["beam_search"]["proof_tree_telemetry"]

    lines: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}">',
        "<style>",
        "text { font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif; }",
        ".title { font-size: 16px; font-weight: 700; fill: #0f172a; }",
        ".sub { font-size: 11px; fill: #475569; }",
        ".ptitle { font-size: 13px; font-weight: 700; fill: #1e293b; }",
        ".lbl { font-size: 10px; fill: #334155; }",
        ".val { font-size: 9.5px; font-weight: 600; fill: #0f172a; }",
        ".axis { stroke: #94a3b8; stroke-width: 1; }",
        ".grid { stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }",
        ".card { fill: #ffffff; stroke: #cbd5e1; stroke-width: 1; rx: 8; }",
        "</style>",
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#f8fafc"/>',
        f'<text x="24" y="30" class="title">Track 6.3 Live Lean 4.36.0 Prover: {n_tot}-Theorem Ablation ({n_tr} Train / {n_ood} OOD) &amp; Proof-Tree Telemetry</text>',
        f'<text x="24" y="48" class="sub">Live Compiles: {ct["live_lean_compiles"]} | Median {ct["median_compile_ms"]}ms / p95 {ct["p95_compile_ms"]}ms | Anti-Cheat: {ac["vectors_blocked"]}/{ac["vectors_tested"]} | Standard Axioms: {bm_tel["standard_axiom_certified"]}/{n_tot} (0 sorry/axiom cheats)</text>',
    ]

    # --- Panel A: Strategy Escalation (Train / OOD / Overall) ---
    px, py, pw, ph = 20, 64, 370, 356
    lines.append(f'<rect x="{px}" y="{py}" width="{pw}" height="{ph}" class="card"/>')
    lines.append(f'<text x="{px + 14}" y="{py + 24}" class="ptitle">A. Strategy Pass@k Escalation</text>')
    lines.append(f'<text x="{px + 14}" y="{py + 40}" class="sub">Zero-leakage symbolic beam search on live Lean 4.36.0</text>')

    ax0, ax1 = px + 44, px + pw - 18
    ay0, ay1 = py + 62, py + ph - 54
    for pct in (0, 25, 50, 75, 100):
        yy = ay1 - (pct / 100.0) * (ay1 - ay0)
        cls = "axis" if pct == 0 else "grid"
        lines.append(f'<line x1="{ax0}" y1="{yy:.1f}" x2="{ax1}" y2="{yy:.1f}" class="{cls}"/>')
        lines.append(f'<text x="{ax0 - 6}" y="{yy + 3:.1f}" text-anchor="end" class="lbl">{pct}%</text>')

    st = report["strategies"]
    bars_a = [
        ("Single\npass@1", st["single_shot"]["overall"]["pass_at_1_rate"] * 100, st["single_shot"]["test_ood"]["pass_at_1_rate"] * 100),
        ("MultiTurn\npass@4", st["multiturn_repair"]["overall"]["pass_at_4_rate"] * 100, st["multiturn_repair"]["test_ood"]["pass_at_4_rate"] * 100),
        ("Beam\npass@4", st["beam_search"]["overall"]["pass_at_4_rate"] * 100, st["beam_search"]["test_ood"]["pass_at_4_rate"] * 100),
        ("Beam\npass@8", st["beam_search"]["overall"]["pass_at_8_rate"] * 100, st["beam_search"]["test_ood"]["pass_at_8_rate"] * 100),
    ]
    gw = (ax1 - ax0) / len(bars_a)
    bw = 22.0
    for i, (lbl, ov, ood) in enumerate(bars_a):
        cx = ax0 + gw * (i + 0.5)
        for j, (vp, col) in enumerate(((ov, "#0284c7"), (ood, "#0d9488"))):
            x = cx + (j - 1) * (bw + 4) + 2
            bh = (vp / 100.0) * (ay1 - ay0)
            y = ay1 - bh
            lines.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{bw:.1f}" height="{max(1.5, bh):.1f}" fill="{col}" rx="2"/>')
            lines.append(f'<text x="{x + bw / 2:.1f}" y="{y - 4:.1f}" text-anchor="middle" class="val">{vp:.0f}%</text>')
        l1, l2 = lbl.split("\n")
        lines.append(f'<text x="{cx:.1f}" y="{ay1 + 14}" text-anchor="middle" class="lbl">{l1}</text>')
        lines.append(f'<text x="{cx:.1f}" y="{ay1 + 26}" text-anchor="middle" class="lbl">{l2}</text>')

    for j, (lbl, col) in enumerate((("Overall", "#0284c7"), ("Held-Out OOD Test", "#0d9488"))):
        ox = px + 60 + j * 130
        oy = py + ph - 14
        lines.append(f'<rect x="{ox}" y="{oy - 8}" width="10" height="8" fill="{col}" rx="2"/>')
        lines.append(f'<text x="{ox + 14}" y="{oy - 1}" class="lbl">{lbl}</text>')

    # --- Panel B: 5-Domain Pass Rate Breakdown ---
    bx, by, bpw, bph = 410, 64, 380, 356
    lines.append(f'<rect x="{bx}" y="{by}" width="{bpw}" height="{bph}" class="card"/>')
    lines.append(f'<text x="{bx + 14}" y="{by + 24}" class="ptitle">B. 5-Domain Pass Rate ({n_tot // 5} Theorems / Domain)</text>')
    lines.append(f'<text x="{bx + 14}" y="{by + 40}" class="sub">Single-Shot vs Multi-Turn vs Beam Search pass@8</text>')

    bx0, bx1 = bx + 98, bx + bpw - 34
    by0, by1 = by + 64, by + bph - 44
    for pct in (0, 50, 100):
        xx = bx0 + (pct / 100.0) * (bx1 - bx0)
        cls = "axis" if pct == 0 else "grid"
        lines.append(f'<line x1="{xx:.1f}" y1="{by0}" x2="{xx:.1f}" y2="{by1}" class="{cls}"/>')
        lines.append(f'<text x="{xx:.1f}" y="{by1 + 14}" text-anchor="middle" class="lbl">{pct}%</text>')

    dom_labels = {
        "logic": "Logic",
        "nat_induction": "Nat Induction",
        "number_theory": "Number Theory",
        "list_ds": "Lists & Trees",
        "order_ineq": "Order & Ineq",
    }
    row_h = (by1 - by0) / len(DOMAINS)
    for i, dom in enumerate(DOMAINS):
        ry = by0 + i * row_h + 6
        lines.append(f'<text x="{bx0 - 8}" y="{ry + 22:.1f}" text-anchor="end" class="lbl">{dom_labels[dom]}</text>')
        r_ss = st["single_shot"]["by_domain"][dom]["pass_at_1_rate"] * 100
        r_mt = st["multiturn_repair"]["by_domain"][dom]["pass_at_4_rate"] * 100
        r_bm = st["beam_search"]["by_domain"][dom]["pass_at_8_rate"] * 100
        for j, (vp, col) in enumerate(((r_ss, "#94a3b8"), (r_mt, "#f59e0b"), (r_bm, "#0284c7"))):
            ww = max(2.0, (vp / 100.0) * (bx1 - bx0))
            yy = ry + j * 11
            lines.append(f'<rect x="{bx0}" y="{yy:.1f}" width="{ww:.1f}" height="9" fill="{col}" rx="2"/>')
            if j == 2:
                lines.append(f'<text x="{bx0 + ww + 4:.1f}" y="{yy + 8:.1f}" class="val">{vp:.0f}%</text>')

    for j, (lbl, col) in enumerate((("Single", "#94a3b8"), ("MultiTurn", "#f59e0b"), ("Beam pass@8", "#0284c7"))):
        ox = bx + 36 + j * 112
        oy = by + bph - 14
        lines.append(f'<rect x="{ox}" y="{oy - 8}" width="10" height="8" fill="{col}" rx="2"/>')
        lines.append(f'<text x="{ox + 14}" y="{oy - 1}" class="lbl">{lbl}</text>')

    # --- Panel C: Proof-Tree & Tactic-Family Telemetry ---
    cx, cy, cpw, cph = 810, 64, 370, 356
    lines.append(f'<rect x="{cx}" y="{cy}" width="{cpw}" height="{cph}" class="card"/>')
    lines.append(f'<text x="{cx + 14}" y="{cy + 24}" class="ptitle">C. Proof-Tree &amp; Tactic-Family Telemetry</text>')
    lines.append(
        f'<text x="{cx + 14}" y="{cy + 40}" class="sub">Nodes={bm_tel["total_proof_tree_nodes_evaluated"]} | AvgDepth={bm_tel["avg_search_depth"]} | AvgClauses={bm_tel["avg_tactic_clauses"]} | Branch={bm_tel["avg_branching_factor"]}</text>'
    )

    fams = list(bm_tel["tactic_family_counts"].items())[:7]
    fx0, fx1 = cx + 132, cx + cpw - 38
    fy0, fy1 = cy + 68, cy + cph - 70
    max_cnt = max((c for _, c in fams), default=1)
    step_y = (fy1 - fy0) / max(1, len(fams))
    colors = ("#0284c7", "#0d9488", "#6366f1", "#f59e0b", "#ec4899", "#10b981", "#64748b")
    for i, (fam, cnt) in enumerate(fams):
        yy = fy0 + i * step_y + 4
        ww = max(3.0, (cnt / float(max_cnt)) * (fx1 - fx0))
        lines.append(f'<text x="{fx0 - 8}" y="{yy + 12:.1f}" text-anchor="end" class="lbl">{fam}</text>')
        lines.append(f'<rect x="{fx0}" y="{yy:.1f}" width="{ww:.1f}" height="16" fill="{colors[i % len(colors)]}" rx="3"/>')
        lines.append(f'<text x="{fx0 + ww + 5:.1f}" y="{yy + 12:.1f}" class="val">{cnt}</text>')

    # Depth histogram summary footer box
    dh_str = "  ".join(f"{k.replace('depth_', 'd=')}: {v}" for k, v in bm_tel["solved_depth_histogram"].items())
    lines.append(f'<rect x="{cx + 14}" y="{cy + cph - 52}" width="{cpw - 28}" height="38" fill="#f1f5f9" stroke="#cbd5e1" rx="6"/>')
    lines.append(f'<text x="{cx + 24}" y="{cy + cph - 35}" class="val">Solved Search-Depth Distribution:</text>')
    lines.append(f'<text x="{cx + 24}" y="{cy + cph - 21}" class="lbl">{dh_str}</text>')

    lines.append("</svg>\n")
    svg_path.write_text("\n".join(lines), encoding="utf-8")


def run_ablation(
    *,
    suite_size: int = 85,
    outer_workers: int = 4,
    export_dir: Path | None = None,
    json_out: Path | None = None,
    svg_out: Path | None = None,
) -> dict[str, Any]:
    if suite_size == 60:
        suite = build_60_theorem_suite()
    elif suite_size == 85:
        suite = build_85_theorem_suite()
    else:
        raise ValueError(f"Unsupported suite_size={suite_size}; expected 60 or 85")

    lean_ver = _lean_version_string()
    verifier = HardenedLean4Verifier(timeout_sec=15.0, enable_cache=True, require_axiom_audit=True)

    t_all = time.perf_counter()

    t0 = time.perf_counter()
    ss_trajs = solve_batch_parallel(
        suite, verifier, strategy="single_shot", max_evals=1, outer_workers=outer_workers
    )
    ss_wall_s = time.perf_counter() - t0

    t1 = time.perf_counter()
    mt_trajs = solve_batch_parallel(
        suite, verifier, strategy="multiturn_repair", max_evals=4, outer_workers=outer_workers
    )
    mt_wall_s = time.perf_counter() - t1

    t2 = time.perf_counter()
    bm_trajs = solve_batch_parallel(
        suite,
        verifier,
        strategy="beam_search",
        max_evals=8,
        beam_width=3,
        outer_workers=outer_workers,
        beam_workers=1,
    )
    bm_wall_s = time.perf_counter() - t2

    ac_report = run_live_anticheat_audit(verifier)

    total_wall_s = time.perf_counter() - t_all
    latencies = sorted(verifier.compile_latencies_ms)
    median_ms = round(statistics.median(latencies), 1) if latencies else 0.0
    p95_ms = round(latencies[min(len(latencies) - 1, int(0.95 * len(latencies)))], 1) if latencies else 0.0
    mean_ms = round(sum(latencies) / len(latencies), 1) if latencies else 0.0

    sharegpt_train_n = 0
    sharegpt_all_n = 0
    grpo_all_n = 0
    grpo_pos_n = 0
    grpo_neg_n = 0
    if export_dir is not None:
        export_dir.mkdir(parents=True, exist_ok=True)
        train_bm = [t for t in bm_trajs if t.split == "train"]
        sharegpt_train_n = export_pro_sharegpt_jsonl(train_bm, export_dir / "sharegpt_sft_train.jsonl")
        sharegpt_all_n = export_pro_sharegpt_jsonl(bm_trajs, export_dir / f"sharegpt_sft_all{suite_size}.jsonl")
        grpo_path = export_dir / f"grpo_trajectories_all{suite_size}.jsonl"
        grpo_all_n = export_pro_grpo_jsonl(bm_trajs, grpo_path)
        for line in grpo_path.read_text(encoding="utf-8").splitlines():
            row = json.loads(line)
            if row["verified"]:
                grpo_pos_n += 1
            else:
                grpo_neg_n += 1

    report: dict[str, Any] = {
        "lean_version": lean_ver,
        "suite_size": suite_size,
        "n_theorems": len(suite),
        "n_train": sum(1 for s in suite if s.split == "train"),
        "n_test_ood": sum(1 for s in suite if s.split == "test"),
        "domains": {d: sum(1 for s in suite if s.domain == d) for d in DOMAINS},
        "strategies": {
            "single_shot": {
                "wall_s": round(ss_wall_s, 2),
                **_summarize_trajectories(ss_trajs, budget=1),
            },
            "multiturn_repair": {
                "wall_s": round(mt_wall_s, 2),
                **_summarize_trajectories(mt_trajs, budget=4),
            },
            "beam_search": {
                "wall_s": round(bm_wall_s, 2),
                **_summarize_trajectories(bm_trajs, budget=8),
            },
        },
        "compile_telemetry": {
            "total_wall_s": round(total_wall_s, 2),
            "live_lean_compiles": verifier.total_compiles,
            "verifier_cache_hits": verifier.cache_hits,
            "mean_compile_ms": mean_ms,
            "median_compile_ms": median_ms,
            "p95_compile_ms": p95_ms,
        },
        "anti_cheat_audit": ac_report,
        "exports": {
            "sharegpt_sft_train": sharegpt_train_n,
            f"sharegpt_sft_all{suite_size}": sharegpt_all_n,
            "grpo_steps_total": grpo_all_n,
            "grpo_steps_positive": grpo_pos_n,
            "grpo_steps_negative": grpo_neg_n,
        },
    }

    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    if svg_out is not None:
        render_telemetry_svg(report, svg_out)

    return report


def main() -> int:
    parser = argparse.ArgumentParser(description="Live Lean v4.36.0 85-Theorem Ablation (AIHT2027 Track 6.3)")
    parser.add_argument("--suite", type=int, choices=(60, 85), default=85)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--export-dir", type=Path, default=PROJECT_ROOT / "outputs" / "lean4_pro")
    parser.add_argument(
        "--json-out",
        type=Path,
        default=PROJECT_ROOT / "benchmarks" / "lean4_pro_85thm_report.json",
    )
    parser.add_argument(
        "--svg-out",
        type=Path,
        default=PROJECT_ROOT / "assets" / "lean4_85thm_telemetry.svg",
    )
    args = parser.parse_args()

    rep = run_ablation(
        suite_size=args.suite,
        outer_workers=args.workers,
        export_dir=args.export_dir,
        json_out=args.json_out,
        svg_out=args.svg_out,
    )

    print(f"Lean Toolchain : {rep['lean_version']}")
    print(f"Benchmark      : {rep['n_theorems']} theorems ({rep['n_train']} train / {rep['n_test_ood']} OOD test)")
    print(
        f"Live Compiles  : {rep['compile_telemetry']['live_lean_compiles']} compiles "
        f"(cache hits={rep['compile_telemetry']['verifier_cache_hits']}, "
        f"median={rep['compile_telemetry']['median_compile_ms']}ms, "
        f"p95={rep['compile_telemetry']['p95_compile_ms']}ms, "
        f"wall={rep['compile_telemetry']['total_wall_s']}s)"
    )
    print(
        f"Anti-Cheat     : {rep['anti_cheat_audit']['vectors_blocked']}/{rep['anti_cheat_audit']['vectors_tested']} "
        f"blocked ({rep['anti_cheat_audit']['rejection_rate']*100:.1f}%), "
        f"comment_fp={rep['anti_cheat_audit']['benign_comment_false_positive']}"
    )
    print(f"\nStrategy Comparison (Train {rep['n_train']} / Held-Out OOD Test {rep['n_test_ood']} / Overall {rep['n_theorems']}):")
    print(f"{'Strategy':<18} {'Split':<10} {'pass@1':>12} {'pass@4':>12} {'pass@8':>12} {'AvgEvals':>9} {'Pruned':>7}")
    print("-" * 86)
    for strat_name in ("single_shot", "multiturn_repair", "beam_search"):
        st = rep["strategies"][strat_name]
        for sp_lbl, key in (("train", "train"), ("test_ood", "test_ood"), ("overall", "overall")):
            sl = st[key]
            p1 = f"{sl['pass_at_1']}/{sl['n']} ({sl['pass_at_1_rate']*100:4.1f}%)"
            p4 = (
                f"{sl['pass_at_4']}/{sl['n']} ({sl['pass_at_4_rate']*100:4.1f}%)"
                if "pass_at_4" in sl
                else "    -       "
            )
            p8 = (
                f"{sl['pass_at_8']}/{sl['n']} ({sl['pass_at_8_rate']*100:4.1f}%)"
                if "pass_at_8" in sl
                else "    -       "
            )
            print(f"{strat_name:<18} {sp_lbl:<10} {p1:>12} {p4:>12} {p8:>12} {sl['avg_evals']:>9.2f} {sl['goal_cache_pruned']:>7d}")
        if st["unsolved_ids"]:
            print(f"  Unsolved ({strat_name}): {st['unsolved_ids']}")
        print("-" * 86)

    tel = rep["strategies"]["beam_search"]["proof_tree_telemetry"]
    print(
        f"\nProof-Tree Telemetry (beam_search): nodes={tel['total_proof_tree_nodes_evaluated']} | "
        f"avg_depth={tel['avg_search_depth']} (max={tel['max_search_depth']}) | "
        f"avg_clauses={tel['avg_tactic_clauses']} (max={tel['max_tactic_clauses']}) | "
        f"branching={tel['avg_branching_factor']} | std_axioms={tel['standard_axiom_certified']}/{rep['n_theorems']}"
    )
    print(f"  Depth hist  : {tel['solved_depth_histogram']}")
    print(f"  Tactic fams : {tel['tactic_family_counts']}")

    print("\nDomain Breakdown (beam_search pass@8):")
    for dom in DOMAINS:
        ds = rep["strategies"]["beam_search"]["by_domain"][dom]
        print(
            f"  {dom:<15} pass@1={ds['pass_at_1']:2d}/{ds['n']} "
            f"pass@4={ds['pass_at_4']:2d}/{ds['n']} "
            f"pass@8={ds['pass_at_8']:2d}/{ds['n']} ({ds['pass_at_8_rate']*100:5.1f}%)"
        )

    ex = rep["exports"]
    print(
        f"\nExports: ShareGPT train={ex['sharegpt_sft_train']}, all={ex[f'sharegpt_sft_all{args.suite}']} | "
        f"GRPO steps={ex['grpo_steps_total']} (pos={ex['grpo_steps_positive']}, neg={ex['grpo_steps_negative']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
