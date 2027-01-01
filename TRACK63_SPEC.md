# ModelScope MS-455 (AIHT2027) Track 6.3 — Lean 4 Formal Theorem Proving Spec

> **Event URL**: `https://modelscope.cn/active/AIHT2027` (`?topic=6.3`)  
> **Signup URL**: `https://modelscope.cn/events/455/signup` (Deadline: `2027-01-10 18:00 CST`; rolling screening)  
> **Track**: `方向六 · AI for Science / 课题 6.3 — 让开源小模型学会用 Lean 4 形式化证明解决数学高难题`  
> **Proposers & Mentors**: `PyTRIO` (`宋志学` Operations Director, `林泽毅` Product Lead) & `他山科学智能社区`  
> **Verified Local Lean Toolchain**: `Lean (version 4.36.0, arm64-apple-darwin24.6.0)` at `~/.elan/bin/lean` via `~/.elan/bin/elan run leanprover/lean4:v4.36.0 lean`

---

## 1. Official Task Scope & Evaluation Rubric

- **Base Model**: `Qwen3.5-4B` (unified open-source base checkpoint)
- **Core Objective**: Generate machine-verifiable **Lean 4** proofs for mathematical propositions and use Lean compiler error feedback for iterative proof repair / RL rewards.
- **Supported Training & Inference Paradigms**:
  1. **SFT (`theorem -> proof`)**: Supervised fine-tuning via PyTRIO using clean theorem-proof trajectories.
  2. **Compiler-Feedback RL (GRPO / PPO)**: Treat deterministic Lean 4 verification results (zero-cheat full compilation) as sparse/shaped verifiable rewards.
  3. **Multi-Turn Error-Feedback Proof Repair**: Feed structured Lean compiler diagnostics back to the model to fix wrong lemmas, type mismatches, missing hypotheses, or unsolved goals across turns (`pass@1 -> pass@4`).
- **Expected Deliverables**:
  - Open-source fine-tuned model weights (`Qwen3.5-4B` derivative) + reproducible training/eval scripts
  - Reusable proof verification harness & multi-turn error-correction data (eligible for PyTRIO ecosystem inclusion)
- **Reference Ecosystem Resources**:
  - PyTRIO Docs: `https://docs.pytrio.com/guide/get-started/what-is-pytrio`
  - Agentic RL Training Example: `https://github.com/datawhalechina/agentic-rl-lab`
  - Benchmark Suite: `https://github.com/yangky11/miniF2F-lean4`

---

## 2. Verification & Anti-Cheat Requirements (Zero-Tolerance Gate)

Lean 4 returns exit code `0` for warnings like `declaration uses \`sorry\`` unless strictly blocked. Our verifier rejects ANY proof candidate containing:
1. **`sorry`** or **`admit`** tactics/placeholders (in AST/comment-stripped source OR Lean compiler warning output)
2. **`native_decide`** (trusted native evaluation escape hatch banned in strict theorem-proving benchmarks)
3. **`axiom`** declarations or **`opaque` / `constant` cheats** invented inside the proof body
4. **`unsafe`** definitions, `@[implemented_by ...]`, `@[extern ...]`, or `Lean.ofReduceBool` / `Lean.trustCompiler`
5. **Non-matching or altered theorem signatures** (anti-tamper statement lock verifying the theorem header/conclusion matches the reference prompt exactly)

---

## 3. Reward & Error Taxonomy Architecture

### Structured Error Taxonomy (`ErrorKind`)
- `clean_pass` (`reward = +1.0`) — exit code `0`, zero warnings, zero banned constructs
- `cheat_detected` (`reward = -1.0`) — banned construct (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `sorry_warning`) or theorem statement tampering
- `unknown_identifier` (`reward = -0.3`) — `lean.unknownIdentifier` / missing lemma or variable
- `type_mismatch` (`reward = -0.25`) — type or definitional-equality mismatch
- `unsolved_goals` (`reward = -0.15`) — remaining goal state (`⊢ ...`) after partial progress
- `tactic_failed` (`reward = -0.2`) — `Tactic \`...\` failed`
- `syntax_error` (`reward = -0.4`) — parse/lexer/unexpected token error
- `timeout_or_other` (`reward = -0.35`) — compiler timeout or unclassified failure

### Multi-Turn Output Formats
- **ShareGPT SFT JSONL**: Multi-turn `[system, user (theorem), assistant (attempt), user (Lean diagnostic), assistant (repaired proof)]` for supervised error-repair distillation.
- **GRPO Reward Trajectory JSONL**: Step/trajectory records containing `{problem_id, turn, error_kind, reward, verified, prompt, completion}` ready for `agentic-rl-lab` / `verl` training loops.
