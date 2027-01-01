"""Non-saturated 12-theorem hard challenge suite (pure Lean 4.36.0, `Init`-only).

Designed specifically to avoid heuristic saturation: these theorems require
generalized induction hypotheses, auxiliary lemmas, nested recursive definitions,
or multi-variable algebraic identities that challenge symbolic tactic baselines
and serve as an honest benchmark target for neural proposers (e.g. Qwen3.5-4B).
"""

from __future__ import annotations

from src.lean4_pro.theorem_suite import TheoremSpec

_PREAMBLE_FIB = """def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n"""

_PREAMBLE_ALT_SUM = """def pow4Sum : Nat → Nat
  | 0 => 0
  | n + 1 => pow4Sum n + 4 ^ n"""

_PREAMBLE_TRI = """def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)"""

_PREAMBLE_REV_LEN = """def myRev : List Nat → List Nat
  | [] => []
  | x :: xs => myRev xs ++ [x]"""

_PREAMBLE_BST = """inductive BTree (α : Type) where
  | empty : BTree α
  | branch : α → BTree α → BTree α → BTree α

def BTree.height {α : Type} : BTree α → Nat
  | .empty => 0
  | .branch _ l r => 1 + max (height l) (height r)

def BTree.nodes {α : Type} : BTree α → Nat
  | .empty => 0
  | .branch _ l r => 1 + nodes l + nodes r

def BTree.flip {α : Type} : BTree α → BTree α
  | .empty => .empty
  | .branch x l r => .branch x (flip r) (flip l)"""


def build_hard_12_challenge_suite() -> list[TheoremSpec]:
    """Return 12 kernel-verified hard `Init`-only Lean 4.36.0 challenge theorems."""
    return [
        # 1. logic: Peirce-adjacent / classical double-negation contrapositive chain
        TheoremSpec(
            problem_id="hard_logic_01_peirce",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_logic_01_peirce (P Q : Prop) : ((P → Q) → P) → P",
            initial_attempt="by decide",
            reference_proof="""by
  intro h
  by_cases hp : P
  · exact hp
  · exact h (fun p => False.elim (hp p))""",
        ),
        # 2. logic: Drinker-style classical implication disjunction
        TheoremSpec(
            problem_id="hard_logic_02_imply_or",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_logic_02_imply_or (P Q R : Prop) : ((P ∧ Q) → R) → ((P → R) ∨ (Q → R))",
            initial_attempt="by simp",
            reference_proof="""by
  intro h
  by_cases hp : P
  · exact Or.inr (fun hq => h ⟨hp, hq⟩)
  · exact Or.inl (fun p => False.elim (hp p))""",
        ),
        # 3. nat_induction: Cassini-free Fibonacci sum identity sum_{i=0}^{n} fib(i) + 1 = fib(n+2)
        TheoremSpec(
            problem_id="hard_nat_01_fib_sum",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_FIB + """

def fibSum : Nat → Nat
  | 0 => 0
  | n + 1 => fibSum n + fib (n + 1)""",
            theorem_header="theorem hard_nat_01_fib_sum (n : Nat) : fibSum n + 1 = fib (n + 2)",
            initial_attempt="by rfl",
            reference_proof="""by
  induction n with
  | zero => decide
  | succ k ih =>
    simp [fibSum, fib] at ih ⊢
    omega""",
        ),
        # 4. nat_induction: Geometric series base 4: 3 * pow4Sum n + 1 = 4 ^ n
        TheoremSpec(
            problem_id="hard_nat_02_pow4_sum",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_ALT_SUM,
            theorem_header="theorem hard_nat_02_pow4_sum (n : Nat) : 3 * pow4Sum n + 1 = 4 ^ n",
            initial_attempt="by simp [pow4Sum]",
            reference_proof="""by
  induction n with
  | zero => decide
  | succ k ih =>
    simp [pow4Sum, Nat.pow_succ] at ih ⊢
    omega""",
        ),
        # 5. nat_induction: Odd Fibonacci index recurrence fib(n+3) = 2*fib(n+1) + fib(n)
        TheoremSpec(
            problem_id="hard_nat_03_fib_skip",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_FIB,
            theorem_header="theorem hard_nat_03_fib_skip (n : Nat) : fib (n + 3) = 2 * fib (n + 1) + fib n",
            initial_attempt="by omega",
            reference_proof="""by
  have h1 : fib (n + 3) = fib (n + 2) + fib (n + 1) := rfl
  have h2 : fib (n + 2) = fib (n + 1) + fib n := rfl
  omega""",
        ),
        # 6. number_theory: Fermat mod 5 (n^5 % 5 = n % 5)
        TheoremSpec(
            problem_id="hard_nt_01_fermat_mod5",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_nt_01_fermat_mod5 (n : Nat) : (n ^ 5) % 5 = n % 5",
            initial_attempt="by omega",
            reference_proof="""by
  have hpow : n ^ 5 = n * (n * (n * (n * n))) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  rw [hpow]
  have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hm with h | h | h | h | h <;>
    simp [Nat.mul_mod, h]""",
        ),
        # 7. number_theory: 24 divides (2n+1)^2 - 1 = 4n(n+1), i.e., 8 | (2n+1)^2 - 1
        TheoremSpec(
            problem_id="hard_nt_02_odd_sq_mod8",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_nt_02_odd_sq_mod8 (n : Nat) : ((2 * n + 1) * (2 * n + 1)) % 8 = 1",
            initial_attempt="by omega",
            reference_proof="""by
  have hm : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
      n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by omega
  rcases hm with h | h | h | h | h | h | h | h <;>
    simp [Nat.mul_mod, Nat.add_mod, h]""",
        ),
        # 8. number_theory: Sum of consecutive squares mod 6 via tri
        TheoremSpec(
            problem_id="hard_nt_03_quad_div4",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_nt_03_quad_div4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1",
            initial_attempt="by omega",
            reference_proof="""by
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h <;>
    simp [Nat.mul_mod, h]""",
        ),
        # 9. list_ds: myRev is an involution (requires helper lemma on append)
        TheoremSpec(
            problem_id="hard_list_01_myrev_invol",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_REV_LEN,
            theorem_header="theorem hard_list_01_myrev_invol (xs : List Nat) : myRev (myRev xs) = xs",
            initial_attempt="by induction xs <;> simp [myRev]",
            reference_proof="""by
  have happ : ∀ (a b : List Nat), myRev (a ++ b) = myRev b ++ myRev a := by
    intro a
    induction a with
    | nil =>
      intro b
      simp [myRev]
    | cons x rest ih =>
      intro b
      simp [myRev, ih b, List.append_assoc]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [myRev, happ, ih]""",
        ),
        # 10. list_ds: BTree height invariant under flip + nodes bound
        TheoremSpec(
            problem_id="hard_list_02_btree_flip_height",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_BST,
            theorem_header="theorem hard_list_02_btree_flip_height {α : Type} (t : BTree α) : t.flip.height = t.height",
            initial_attempt="by rfl",
            reference_proof="""by
  induction t with
  | empty => rfl
  | branch x l r ihl ihr =>
    simp [BTree.flip, BTree.height, ihl, ihr, Nat.max_comm]""",
        ),
        # 11. list_ds: BTree nodes bounded by 2^height - 1
        TheoremSpec(
            problem_id="hard_list_03_btree_nodes_bound",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_BST,
            theorem_header="theorem hard_list_03_btree_nodes_bound {α : Type} (t : BTree α) : t.nodes + 1 ≤ 2 ^ t.height",
            initial_attempt="by induction t <;> simp [BTree.nodes, BTree.height]",
            reference_proof="""by
  induction t with
  | empty => simp [BTree.nodes, BTree.height]
  | branch x l r ihl ihr =>
    have hml : 2 ^ l.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hmr : 2 ^ r.height ≤ 2 ^ max l.height r.height :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    have hstep : 2 ^ (1 + max l.height r.height) = 2 ^ max l.height r.height * 2 := by
      rw [Nat.add_comm, Nat.pow_succ]
    change (1 + l.nodes + r.nodes) + 1 ≤ 2 ^ (1 + max l.height r.height)
    rw [hstep]
    omega""",
        ),
        # 12. order_ineq: 4-variable AM-GM-style sum-of-squares (a+b)^2 <= 2(a^2+b^2)
        TheoremSpec(
            problem_id="hard_ineq_01_cauchy2",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem hard_ineq_01_cauchy2 (a b : Nat) : (a + b) * (a + b) ≤ 2 * (a * a + b * b)",
            initial_attempt="by omega",
            reference_proof="""by
  have aux : ∀ (x d : Nat), (x + (x + d)) * (x + (x + d)) ≤ 2 * (x * x + (x + d) * (x + d)) := by
    intro x d
    have h1 : (x + (x + d)) * (x + (x + d)) =
        4 * (x * x) + 4 * (x * d) + d * d := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
      omega
    have h2 : 2 * (x * x + (x + d) * (x + d)) =
        4 * (x * x) + 4 * (x * d) + 2 * (d * d) := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm]
      omega
    omega
  by_cases h : a ≤ b
  · have := aux a (b - a)
    rwa [Nat.add_sub_of_le h] at this
  · have := aux b (a - b)
    rw [Nat.add_sub_of_le (Nat.le_of_not_ge h)] at this
    simpa [Nat.add_comm] using this""",
        ),
    ]
