---
license: apache-2.0
language:
  - en
  - zh
tags:
  - aiht2027
  - modelscope
  - pytrio
  - lean4
  - formal-verification
  - theorem-proving
  - ai-for-science
  - grpo
frameworks:
  - Python
  - Lean 4
---

[![Open in ModelScope](https://img.shields.io/badge/Open_in-ModelScope-624AFF)](https://modelscope.cn/models/JoeyLee2026/lean4-beam-prover-85)
[![GitHub Repository](https://img.shields.io/badge/GitHub-lean4--beam--prover--85-181717?logo=github)](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85)
[![CI](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85/actions/workflows/ci.yml/badge.svg)](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

> **Dual Open-Source Mirror (AIHT2027 Track 6.3)**:
> - GitHub: `https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85`
> - ModelScope: `https://modelscope.cn/models/JoeyLee2026/lean4-beam-prover-85`
> - Contest Portal: `https://modelscope.cn/active/AIHT2027`

# AIHT2027 Track 6.3 -- Lean 4.36.0 Formal Proving & Compiler-Feedback Repair

Offline pure-Lean-4 (`Init`-only, zero Mathlib) **85-theorem** formal proving benchmark (`50` train / `35` held-out OOD test), 3-layer fail-closed kernel verifier, parallel compiler-feedback best-first beam search engine with tactic-depth & proof-tree telemetry, and pluggable OpenAI-compatible LLM tactic proposer (`Qwen3.5-4B` ready) for **ModelScope MS-455 AIHT2027 Track 6.3** (`Qwen3.5-4B x Lean 4`).

![Track 6.3 Live Lean 4.36.0 85-Theorem Ablation and Proof-Tree Telemetry](assets/lean4_85thm_telemetry.svg)

## Architecture

- **85-Theorem Pure-Lean v4.36.0 Suite (`src/lean4_pro/theorem_suite.py`)**:
  - 5 mathematical domains x 17 theorems (`logic`, `nat_induction`, `number_theory`, `list_ds`, `order_ineq`), split into `50` train and `35` held-out OOD test theorems (`0` Mathlib dependencies, `100%` standard-axiom verified; retains `build_60_theorem_suite()` for backwards compatibility).
  - Covers propositional/first-order logic equivalences, Faulhaber sum-of-squares (`6 * sumSq n = n*(n+1)*(2*n+1)`), Nicomachus sum-of-cubes (`4 * sumCube n = (n*(n+1))^2`), Fermat's Little Theorem mod 3 (`(n^3) % 3 = n % 3`), cubic & senary divisibility (`3 | n(n+1)(n+2)`, `6 | n(n+1)(2n+1)`), binary tree leaf-node theorems (`t.leaves = t.size + 1`), tail-recursive list accumulators (`sumAcc xs acc = sumList xs + acc`), and non-linear inequalities (AM-GM, QM-AM, 3-variable Cauchy-Schwarz `ab + bc + ca <= a^2 + b^2 + c^2`).
- **3-Layer Fail-Closed Kernel Verifier (`src/lean4_pro/verifier.py`, `goal_parser.py`)**:
  1. Comment-stripped static anti-cheat scanner rejecting `sorry`, `admit`, `sorryAx`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `Lean.ofReduceBool`, and metaprogramming escapes.
  2. Exact theorem-header and preamble statement lock preventing goal tampering.
  3. Live Lean `v4.36.0` compilation with zero-warning gate + live kernel `#print axioms` verification (`11/11` adversarial anti-cheat vectors blocked, `0` false positives on comments).
- **Zero-Leakage Compiler-Feedback Beam Search (`src/lean4_pro/search_engine.py`)**:
  - Operates strictly on `TheoremPrompt` (visible preamble + theorem header + live compiler goals/diagnostics) with zero problem-ID lookup or proof hardcoding.
  - Dynamically parses `inductive` declarations, binders, and multi-case `GoalBlock`s with canonical goal-state deduplication caching, subgoal-guided refinement, and full tactic-depth / proof-tree telemetry.
- **Pluggable `Qwen3.5-4B` OpenAI-Compatible Tactic Proposer (`src/lean4_pro/llm_proposer.py`)**:
  - `OpenAICompatibleTacticProposer` connects any OpenAI-compatible `/v1/chat/completions` endpoint (`Qwen3.5-4B` on vLLM / SGLang / Ollama / MLX) directly into `solve_best_first_beam(..., tactic_proposer=...)`.
  - Pre-screens LLM candidates against banned cheat tokens prior to compilation and falls back seamlessly to deterministic live Lean `4.36.0` beam search when offline.
- **MVP Harness (`src/lean4_repair_harness.py`, `benchmarks/run_repair_ablation.py`)**: 20-theorem baseline harness (`20/20`) retained alongside the 85-theorem Pro suite.

## Verified Live Lean v4.36.0 85-Theorem Ablation Results (`Deterministic Heuristic Proposer Baseline`)

*Measured live against `Lean v4.36.0` (`397` live compiles, `273` cache hits, `median 270.7 ms`, `p95 309.1 ms`, `wall 27.4 s`, `11/11` anti-cheat blocked, `85/85` kernel standard-axiom certified) using **`Deterministic Heuristic Proposer Baseline (0 live LLM calls; avg_depth=1.07)`** -- **not** neural `Qwen3.5-4B` results. Neural `Qwen3.5-4B` proposals attach via `OpenAICompatibleTacticProposer` when an endpoint is configured:*

| Strategy (Budget) | Train (50) | Held-Out OOD Test (35) | Overall (85) | Avg Evals | Goal-Cache Pruned |
|---|---:|---:|---:|---:|---:|
| `single_shot` (`pass@1`) | `5/50` (`10.0%`) | `5/35` (`14.3%`) | `10/85` (`11.8%`) | `1.00` | `0` |
| `multiturn_repair` (`pass@4`) | `29/50` (`58.0%`) | `14/35` (`40.0%`) | `43/85` (`50.6%`) | `2.89` | `0` |
| **`beam_search` (`pass@4`)** | **`44/50` (`88.0%`)** | **`25/35` (`71.4%`)** | **`69/85` (`81.2%`)** | **`2.73`** | **`2`** |
| **`beam_search` (`pass@8`)** | **`50/50` (`100.0%`)** | **`35/35` (`100.0%`)** | **`85/85` (`100.0%`)** | **`2.73`** | **`2`** |

- **Proof-Tree & Tactic-Depth Telemetry (`beam_search`)**: `232` proof-tree nodes evaluated, `avg_search_depth=1.07` (`depth_0: 10`, `depth_1: 59`, `depth_2: 16`), `avg_tactic_clauses=3.11` (`max=26`), `avg_branching_factor=1.62`, tactic families: `structural_induction (23)`, `logic_simp_grind (18)`, `order_ineq_arith (17)`, `modular_divisibility (11)`, `direct_initial (10)`, `core_lemma_synthesis (3)`, `subgoal_refinement (3)`.
- **Anti-Cheat Audit**: `11/11` (`100.0%`) live Lean v4.36.0 vectors rejected (`0` comment false positives), `85/85` theorems kernel-verified with `axioms <= {propext, Classical.choice, Quot.sound}`.
- **Training Exports (`outputs/lean4_pro/`)**: `50` train / `85` all-theorem ShareGPT SFT trajectories + `232` GRPO verifier-rewarded steps (`85` positive, `147` negative) formatted for `Qwen3.5-4B`.

## Non-Saturated Hard-12 Challenge Suite (`v0.2.1`, `src/lean4_pro/hard_challenge_suite.py`)

To guard against saturation on the 85-theorem suite, `v0.2.1` adds **12 harder `Init`-only Lean `4.36.0` theorems** across all 5 domains (`12/12` gold proofs kernel-verified with `#print axioms <= {propext, Classical.choice, Quot.sound}`). Under the same **`Deterministic Heuristic Proposer Baseline (0 live LLM calls)`**, the suite is genuinely **non-saturated** (`benchmarks/lean4_pro_hard12_report.json`):

| Strategy (Budget) | Hard-12 Solved | Solve Rate | Unsolved by Heuristic |
|---|---:|---:|---|
| `single_shot` (`pass@1`) | `0/12` | `0.0%` | all 12 |
| `multiturn_repair` (`pass@4`) | `0/12` | `0.0%` | all 12 |
| `beam_search` (`pass@4`) | `5/12` | `41.7%` | 7 remaining |
| **`beam_search` (`pass@8`)** | **`9/12`** | **`75.0%`** | `hard_nt_02_odd_sq_mod8`, `hard_list_01_myrev_invol`, `hard_list_03_btree_nodes_bound` |

The 3 remaining unsolved proofs require explicit auxiliary lemma synthesis (`myRev` append lemma), multi-case modular decomposition mod 8, or monotonicity-bounded exponential induction -- cleanly isolating the headroom for live neural proposers (`Qwen3.5-4B`).

## Plugging In `Qwen3.5-4B` (OpenAI-Compatible Server)

```python
from src.lean4_pro import (
    HardenedLean4Verifier,
    OpenAICompatibleTacticProposer,
    build_85_theorem_suite,
    solve_batch_parallel,
)

verifier = HardenedLean4Verifier(timeout_sec=15.0, require_axiom_audit=True)
proposer = OpenAICompatibleTacticProposer(
    model="Qwen3.5-4B",
    base_url="http://127.0.0.1:8000/v1",
)
trajs = solve_batch_parallel(
    build_85_theorem_suite(),
    verifier,
    strategy="beam_search",
    max_evals=8,
    tactic_proposer=proposer,
)
```

## Quickstart & Verification

```bash
bash verify_all.sh
```

Or step-by-step (ensure Lean `4.36.0` is on `PATH`, e.g. `export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"` or `elan default leanprover/lean4:v4.36.0`; in minimal Docker containers without the Lean binary, `11` live-Lean tests in the original 23-test suite cleanly `skipif`):

```bash
python3 -m pytest -v
python3 benchmarks/run_repair_ablation.py
python3 benchmarks/run_lean4_pro_ablation.py --suite 85 --workers 4
python3 benchmarks/run_hard_challenge_eval.py --workers 4
```

## License

Apache License 2.0 (see [LICENSE](./LICENSE)).
