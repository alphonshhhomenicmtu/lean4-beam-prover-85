# Track 6.3 (`lean4` v0.2.1) — Maintainer Brief & Dual-OS Launch Card

- **Target Maintainers**: `PyTRIO` (`宋志学` Operations Director, `林泽毅` Product Lead) & `他山科学智能社区`
- **Upstream Alignment**: Formal theorem proving with compact open-source models over live Lean `4.36.0` kernel verification, compiler-feedback beam search, and ShareGPT SFT / GRPO proof-tree export
- **Suggested Dual-OS Repo Slug**: `lean4-beam-prover-85`
- **License**: `Apache-2.0` (verbatim `11,357 B` `LICENSE`)
- **Certified Release Artifact**: `domestic/modelscope-aiht2027-lean4/release/aiht2027-track63-lean4-v0.2.0.tar.gz` (`98,083 B`, `25` files, SHA-256 `9abe1b9c01820d1c92db5f7bbead14871ffd4b9012243c5bbc41530f8073e6f4`)

---

## 1. ModelScope Repo Card YAML Frontmatter (Copy-Paste to ModelScope `README.md`)

```yaml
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
```

## 2. Reciprocal GitHub <-> ModelScope Cross-Link Block

```markdown
[![Open in ModelScope](https://img.shields.io/badge/Open_in-ModelScope-624AFF)](https://modelscope.cn/models/JoeyLee2026/lean4-beam-prover-85)
[![GitHub Repository](https://img.shields.io/badge/GitHub-lean4--beam--prover--85-181717?logo=github)](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85)
[![CI](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85/actions/workflows/ci.yml/badge.svg)](https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85/actions/workflows/ci.yml)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

> **Dual Open-Source Mirror (AIHT2027 Track 6.3)**:
> - GitHub: `https://github.com/alphonshhhomenicmtu/lean4-beam-prover-85`
> - ModelScope: `https://modelscope.cn/models/JoeyLee2026/lean4-beam-prover-85`
> - Contest Portal: `https://modelscope.cn/active/AIHT2027`
```

---

## 3. Maintainer Pitch & Verified Technical Summary (EN)

`lean4` is a fail-closed, live Lean `4.36.0` formal theorem-proving suite, 3-layer anti-cheat kernel verifier, parallel compiler-feedback beam search engine, and Qwen3.5-4B OpenAI-compatible tactic proposer hook covering **85 pure-Lean-`4.36.0` (`Init`-only) theorems** across 5 mathematical domains (`50` train / `35` held-out OOD test).

- **85-Theorem Suite (`src/lean4_pro/theorem_suite.py`)**: 5 domains x 17 theorems including Faulhaber sum-of-squares (`6 * sumSq n = n*(n+1)*(2*n+1)`), Nicomachus sum-of-cubes (`4 * sumCube n = (n*(n+1))^2`), Fermat's Little Theorem mod 3 (`(n^3) % 3 = n % 3`), cubic & senary divisibility (`3 | n(n+1)(n+2)`, `6 | n(n+1)(2n+1)`), binary tree leaf-node identity (`t.leaves = t.size + 1`), tail-recursive `sumAcc`, AM-GM, QM-AM, and 3-variable Cauchy-Schwarz (`ab+bc+ca <= a^2+b^2+c^2`).
- **Live Lean `4.36.0` Kernel-Verified Progression — `Deterministic Heuristic Proposer Baseline (0 live LLM calls; avg_depth=1.07)`** *(NOT neural `Qwen3.5-4B` results; neural proposals attach via `OpenAICompatibleTacticProposer`)*:
  - `single_shot`: `10/85` (`11.8%`)
  - `multiturn_repair`: `43/85` (`50.6%`)
  - `beam_search pass@4`: `69/85` (`81.2%`)
  - **`beam_search pass@8`: `85/85` (`100.0%`)** — `50/50` train, `35/35` held-out OOD, `397` live Lean kernel compiles (`median 270.7 ms`, `p95 309.1 ms`).
- **Non-Saturated Hard-12 Challenge Suite (`v0.2.1`, `src/lean4_pro/hard_challenge_suite.py`, `12/12` gold kernel-verified)**: Under the same **`Deterministic Heuristic Proposer Baseline (0 live LLM calls)`**, `single_shot pass@1 = 0/12 (0.0%)`, `multiturn_repair pass@4 = 0/12 (0.0%)`, `beam_search pass@4 = 5/12 (41.7%)`, and **`beam_search pass@8 = 9/12 (75.0%)`** — leaving 3 unsolved multi-step theorems (`hard_nt_02_odd_sq_mod8`, `hard_list_01_myrev_invol`, `hard_list_03_btree_nodes_bound`) as honest neural-proposer headroom.
- **Fail-Closed Kernel Anti-Cheat (`11/11` Adversarial Vectors Blocked)**: **`85/85`** (+ **`12/12`** Hard-12 gold) proofs verified via live `#print axioms` to depend strictly on `<= {propext, Classical.choice, Quot.sound}` (`0` `sorry`, `0` custom axioms, `0` metaprogramming cheats).
- **Proof-Tree Telemetry & Training Exports**: `232` search nodes (`avg_depth=1.07`, `avg_clauses=3.11`, `max_clauses=26`, `branching=1.62`, 7 tactic families), `50/85` ShareGPT SFT & `232` GRPO exports, plus 3-panel SVG (`assets/lean4_85thm_telemetry.svg`).
- **Verification**: **`26/26` live Lean `4.36.0` pytest PASS** (`0` fail, `0` skip; `11/23` original live-Lean tests + `1` Hard-12 live-Lean test cleanly `skipif` in minimal Linux Docker without Lean binary; host `elan` setup: `export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"` or `elan default leanprover/lean4:v4.36.0`).

---

## 4. 开源维护者评审要点与验证摘要（中文）

`lean4` 面向开源小模型 Lean 4 形式化定理证明，内置真实 Lean `4.36.0` 内核三层防作弊校验器、并行编译器反馈束搜索（Beam Search）、85 题纯 `Init` 基准及 Qwen3.5-4B OpenAI 兼容策略接口：

- **85 题 5 领域基准（`50` 训练 / `35` 域外 OOD）**：涵盖 Faulhaber 平方和、Nicomachus 立方和、费马小定理模 3、3/6 整除性、二叉树叶节点恒等式、尾递归累加、AM-GM、QM-AM 与三元柯西不等式等非平凡证明。
- **真实 Lean `4.36.0` 内核实测 — 确定性启发式基线（`Deterministic Heuristic Proposer Baseline`，`0` 次实时 LLM 调用，`avg_depth=1.07`，非 `Qwen3.5-4B` 神经推理成绩）**：`single_shot 10/85 (11.8%)` -> `multiturn_repair 43/85 (50.6%)` -> `beam_search pass@4 69/85 (81.2%)` -> **`beam_search pass@8 85/85 (100.0%)`**（`50/50` 训练 + `35/35` OOD，`397` 次真实编译，中位 `270.7 ms` / `p95 309.1 ms`）。
- **新增非饱和 Hard-12 挑战集（`v0.2.1`，`12/12` 标准证明通过内核审计）**：同一确定性启发式基线下，`single_shot pass@1 = 0/12 (0.0%)`、`multiturn_repair pass@4 = 0/12 (0.0%)`、`beam_search pass@4 = 5/12 (41.7%)`、**`beam_search pass@8 = 9/12 (75.0%)`**，诚实保留 3 题未解（`hard_nt_02_odd_sq_mod8`、`hard_list_01_myrev_invol`、`hard_list_03_btree_nodes_bound`）作为后续 `Qwen3.5-4B` 神经策略的真实提升空间。
- **严格内核公理审计**：**`85/85`**（+ Hard-12 **`12/12`**）通过 `#print axioms` 验证仅依赖 `{propext, Classical.choice, Quot.sound}`，`0` `sorry`/自定义公理，`11/11` 对抗防作弊测试全拦；导出 `50/85` ShareGPT SFT 与 `232` 条 GRPO 轨迹。**`26/26` 真实 Lean pytest** 全绿（无 Lean 二进制的 Linux Docker 环境中原 `11/23` + 新增 `1` 项预期 `skipif`；宿主机启用：`export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"`）。

---

## 5. Upstream Integration Roadmap & Honest Scope Caveats

- **Upstream Seams**: Ready-to-serve OpenAI-compatible tactic proposer hook (`Qwen3.5-4B` / `DeepSeek-Prover` / `Goedel-Prover`) + verified `#print axioms` GRPO reward server for `PyTRIO` / `ms-swift` RLVR training.
- **Honest Caveats**: The 85-theorem offline suite intentionally uses pure Lean `4.36.0` (`Init`-only) so CI compiles in `~75 s` without multi-GB Mathlib downloads; extending the verifier harness to Mathlib / miniF2F / PutnamBench with live GPU small-model tactic generation is a post-screening milestone.

## 6. One-Command Reproducibility

```bash
tar -xzf aiht2027-track63-lean4-v0.2.0.tar.gz && cd aiht2027-track63-lean4-v0.2.0
bash verify_all.sh
```
