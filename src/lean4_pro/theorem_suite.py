"""60-theorem pure-Lean-v4.36.0 (`Init`-only) formal benchmark suite for AIHT2027 Track 6.3.

Spans 5 mathematical domains (12 theorems each = 60 total), partitioned into
36 train and 24 held-out OOD test theorems:
- `logic`         (7 train, 5 test): Propositional & first-order predicate logic
- `nat_induction` (8 train, 4 test): Natural-number induction & recursive arithmetic
- `number_theory` (7 train, 5 test): Divisibility & modular number theory
- `list_ds`       (7 train, 5 test): Lists, tail-recursion, and custom inductive trees
- `order_ineq`    (7 train, 5 test): Orders, lattices, and non-linear inequalities

IMPORTANT: `TheoremSpec.to_prompt()` strips `reference_proof`, `difficulty`, and `domain`
labels before passing a problem to `search_engine.py`, enforcing strict zero-leakage
evaluation on unseen OOD theorems.
"""

from __future__ import annotations

from dataclasses import dataclass

DOMAINS: tuple[str, ...] = (
    "logic",
    "nat_induction",
    "number_theory",
    "list_ds",
    "order_ineq",
)


@dataclass(frozen=True)
class TheoremPrompt:
    """Zero-leakage public prompt view exposed to proof-search agents."""

    problem_id: str
    preamble: str
    theorem_header: str
    initial_attempt: str

    def render_source(self, proof_body: str) -> str:
        prefix = f"{self.preamble.strip()}\n\n" if self.preamble.strip() else ""
        return f"{prefix}{self.theorem_header.strip()} := {proof_body.strip()}\n"


@dataclass(frozen=True)
class TheoremSpec:
    """Complete benchmark entry including ground-truth reference proof (audit-only)."""

    problem_id: str
    domain: str
    split: str  # "train" | "test"
    difficulty: int  # 1=easy, 2=medium, 3=hard
    preamble: str
    theorem_header: str
    initial_attempt: str
    reference_proof: str

    def to_prompt(self) -> TheoremPrompt:
        return TheoremPrompt(
            problem_id=self.problem_id,
            preamble=self.preamble,
            theorem_header=self.theorem_header,
            initial_attempt=self.initial_attempt,
        )

    def render_reference_source(self) -> str:
        return self.to_prompt().render_source(self.reference_proof)


_PREAMBLE_DOUBLE_NAT = """def doubleNat : Nat → Nat
  | 0 => 0
  | n + 1 => doubleNat n + 2"""

_PREAMBLE_SUM_TO = """def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)"""

_PREAMBLE_SUM_ODD = """def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)"""

_PREAMBLE_SUM_POW2 = """def sumPow2 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow2 n + 2 ^ n"""

_PREAMBLE_FACT_NAT = """def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n"""

_PREAMBLE_SUM_EVEN = """def sumEven : Nat → Nat
  | 0 => 0
  | n + 1 => sumEven n + 2 * (n + 1)"""

_PREAMBLE_POW3_SUM = """def pow3Sum : Nat → Nat
  | 0 => 0
  | n + 1 => pow3Sum n + 3 ^ n"""

_PREAMBLE_SUM_LIST = """def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs"""

_PREAMBLE_MY_TREE = """inductive MyTree (α : Type) where
  | leaf : MyTree α
  | node : α → MyTree α → MyTree α → MyTree α

def MyTree.mirror {α : Type} : MyTree α → MyTree α
  | .leaf => .leaf
  | .node x l r => .node x (mirror r) (mirror l)"""

_PREAMBLE_MY_TREE_SIZE = """inductive MyTree (α : Type) where
  | leaf : MyTree α
  | node : α → MyTree α → MyTree α → MyTree α

def MyTree.mirror {α : Type} : MyTree α → MyTree α
  | .leaf => .leaf
  | .node x l r => .node x (mirror r) (mirror l)

def MyTree.size {α : Type} : MyTree α → Nat
  | .leaf => 0
  | .node _ l r => 1 + size l + size r"""

_PREAMBLE_REV_ACC = """def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)"""

_PREAMBLE_MAP_DOUBLE = """def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def mapDouble : List Nat → List Nat
  | [] => []
  | x :: xs => (2 * x) :: mapDouble xs"""

_PREAMBLE_TRIPLE_NAT = """def tripleNat : Nat → Nat
  | 0 => 0
  | n + 1 => tripleNat n + 3"""

_PREAMBLE_SUM_SQ = """def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)"""

_PREAMBLE_SUM_CUBE = """def sumCube : Nat → Nat
  | 0 => 0
  | n + 1 => sumCube n + (n + 1) * (n + 1) * (n + 1)"""

_PREAMBLE_POW4_SUM = """def pow4Sum : Nat → Nat
  | 0 => 0
  | n + 1 => pow4Sum n + 4 ^ n"""

_PREAMBLE_MAP_ADD1 = """def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def mapAdd1 : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: mapAdd1 xs"""

_PREAMBLE_MY_TREE_LEAVES_SIZE = """inductive MyTree (α : Type) where
  | leaf : MyTree α
  | node : α → MyTree α → MyTree α → MyTree α

def MyTree.size {α : Type} : MyTree α → Nat
  | .leaf => 0
  | .node _ l r => 1 + size l + size r

def MyTree.leaves {α : Type} : MyTree α → Nat
  | .leaf => 1
  | .node _ l r => leaves l + leaves r"""

_PREAMBLE_MY_TREE_MIRROR_LEAVES = """inductive MyTree (α : Type) where
  | leaf : MyTree α
  | node : α → MyTree α → MyTree α → MyTree α

def MyTree.mirror {α : Type} : MyTree α → MyTree α
  | .leaf => .leaf
  | .node x l r => .node x (mirror r) (mirror l)

def MyTree.leaves {α : Type} : MyTree α → Nat
  | .leaf => 1
  | .node _ l r => leaves l + leaves r"""

_PREAMBLE_SUM_ACC = """def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumAcc : List Nat → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => sumAcc xs (x + acc)"""


def build_60_theorem_suite() -> tuple[TheoremSpec, ...]:
    """Return the deterministic 60-theorem pure-Lean-4.36.0 benchmark (36 train, 24 OOD test)."""
    return (
        # =====================================================================
        # Domain 1: Propositional & Predicate Logic (7 train, 5 OOD test = 12)
        # =====================================================================
        TheoremSpec(
            problem_id="logic_01",
            domain="logic",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem logic_01 (P Q : Prop) (h : P ∧ Q) : Q ∧ P",
            initial_attempt="by exact ⟨h.2, h.1⟩",
            reference_proof="by exact ⟨h.2, h.1⟩",
        ),
        TheoremSpec(
            problem_id="logic_02",
            domain="logic",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem logic_02 (P Q R : Prop) : (P → Q) → (Q → R) → P → R",
            initial_attempt="by exact wrong_imp_trans",
            reference_proof="by intro h1 h2 hp; exact h2 (h1 hp)",
        ),
        TheoremSpec(
            problem_id="logic_03",
            domain="logic",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem logic_03 (P Q : Prop) : P ∨ Q → Q ∨ P",
            initial_attempt="by rfl",
            reference_proof="by intro h; cases h with | inl hp => exact Or.inr hp | inr hq => exact Or.inl hq",
        ),
        TheoremSpec(
            problem_id="logic_04",
            domain="logic",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_04 (P Q : Prop) : (P → Q) → (¬Q → ¬P)",
            initial_attempt="by simp",
            reference_proof="by intro hpq hnq hp; exact hnq (hpq hp)",
        ),
        TheoremSpec(
            problem_id="logic_05",
            domain="logic",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_05 (P Q R : Prop) : P ∧ (Q ∨ R) ↔ (P ∧ Q) ∨ (P ∧ R)",
            initial_attempt="by intro h; exact h",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_06",
            domain="logic",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_06 (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) → (∀ x, P x) ∧ (∀ x, Q x)",
            initial_attempt="by simp",
            reference_proof="by intro h; exact ⟨fun x => (h x).1, fun x => (h x).2⟩",
        ),
        TheoremSpec(
            problem_id="logic_07",
            domain="logic",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_07 (P Q : Prop) : ((P → Q) → P) → P",
            initial_attempt="by intro h; apply h; intro hp; exact hp",
            reference_proof="by intro h; by_cases hp : P; exact hp; exact h (fun hp' => False.elim (hp hp'))",
        ),
        TheoremSpec(
            problem_id="logic_08",
            domain="logic",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem logic_08 (P Q : Prop) (h1 : P) (h2 : P → Q) : Q",
            initial_attempt="by exact h2 h1",
            reference_proof="by exact h2 h1",
        ),
        TheoremSpec(
            problem_id="logic_09",
            domain="logic",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_09 (P Q : Prop) : ¬(P ∨ Q) ↔ ¬P ∧ ¬Q",
            initial_attempt="by rfl",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_10",
            domain="logic",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_10 (α : Type) (P Q : α → Prop) : (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x)",
            initial_attempt="by rfl",
            reference_proof="by constructor; { intro h; rcases h with ⟨x, hp | hq⟩; { exact Or.inl ⟨x, hp⟩ }; { exact Or.inr ⟨x, hq⟩ } }; { intro h; rcases h with ⟨x, hp⟩ | ⟨x, hq⟩; { exact ⟨x, Or.inl hp⟩ }; { exact ⟨x, Or.inr hq⟩ } }",
        ),
        TheoremSpec(
            problem_id="logic_11",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_11 (P Q : Prop) : ¬(P ∧ Q) ↔ ¬P ∨ ¬Q",
            initial_attempt="by simp",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_12",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_12 (α : Type) (P : α → Prop) (R : Prop) : ((∃ x, P x) → R) ↔ (∀ x, P x → R)",
            initial_attempt="by exact bogus_exists_curry",
            reference_proof="by constructor; { intro h x hx; exact h ⟨x, hx⟩ }; { intro h hex; rcases hex with ⟨x, hx⟩; exact h x hx }",
        ),
        # =====================================================================
        # Domain 2: Natural-Number Induction & Arithmetic (8 train, 4 test = 12)
        # =====================================================================
        TheoremSpec(
            problem_id="nat_01",
            domain="nat_induction",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem nat_01 (a b : Nat) : a + b = b + a",
            initial_attempt="by exact Nat.add_comm a b",
            reference_proof="by exact Nat.add_comm a b",
        ),
        TheoremSpec(
            problem_id="nat_02",
            domain="nat_induction",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem nat_02 (n : Nat) : 0 + n = n",
            initial_attempt="by rfl",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="nat_03",
            domain="nat_induction",
            split="train",
            difficulty=2,
            preamble=_PREAMBLE_DOUBLE_NAT,
            theorem_header="theorem nat_03 (n : Nat) : doubleNat n = 2 * n",
            initial_attempt="by simp [doubleNat]",
            reference_proof="by induction n with | zero => simp [doubleNat] | succ n ih => simp [doubleNat, ih]; omega",
        ),
        TheoremSpec(
            problem_id="nat_04",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_TO,
            theorem_header="theorem nat_04 (n : Nat) : 2 * sumTo n = n * (n + 1)",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => simp [sumTo] | succ n ih => simp [sumTo, Nat.mul_add, Nat.add_mul] at ih ⊢; omega",
        ),
        TheoremSpec(
            problem_id="nat_05",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_ODD,
            theorem_header="theorem nat_05 (n : Nat) : sumOdd n = n * n",
            initial_attempt="by simp [sumOdd]",
            reference_proof="by induction n with | zero => simp [sumOdd] | succ n ih => simp [sumOdd, ih, Nat.mul_add, Nat.add_mul]; omega",
        ),
        TheoremSpec(
            problem_id="nat_06",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_POW2,
            theorem_header="theorem nat_06 (n : Nat) : sumPow2 n + 1 = 2 ^ n",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => simp [sumPow2] | succ n ih => simp [sumPow2, Nat.pow_succ]; omega",
        ),
        TheoremSpec(
            problem_id="nat_07",
            domain="nat_induction",
            split="train",
            difficulty=2,
            preamble=_PREAMBLE_FACT_NAT,
            theorem_header="theorem nat_07 (n : Nat) : 1 ≤ factNat n",
            initial_attempt="by simp [factNat]",
            reference_proof="by induction n with | zero => simp [factNat] | succ n ih => simp [factNat]; exact Nat.mul_pos (Nat.succ_pos n) ih",
        ),
        TheoremSpec(
            problem_id="nat_08",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem nat_08 (n : Nat) : n + 1 ≤ 2 ^ n",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => decide | succ n ih => simp [Nat.pow_succ]; omega",
        ),
        TheoremSpec(
            problem_id="nat_09",
            domain="nat_induction",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem nat_09 (a : Nat) : a * 1 = a",
            initial_attempt="by exact Nat.mul_one a",
            reference_proof="by exact Nat.mul_one a",
        ),
        TheoremSpec(
            problem_id="nat_10",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_SUM_EVEN,
            theorem_header="theorem nat_10 (n : Nat) : sumEven n = n * (n + 1)",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => simp [sumEven] | succ n ih => simp [sumEven, ih, Nat.mul_add, Nat.add_mul]; omega",
        ),
        TheoremSpec(
            problem_id="nat_11",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_POW3_SUM,
            theorem_header="theorem nat_11 (n : Nat) : 2 * pow3Sum n + 1 = 3 ^ n",
            initial_attempt="by simp [pow3Sum]",
            reference_proof="by induction n with | zero => simp [pow3Sum] | succ n ih => simp [pow3Sum, Nat.pow_succ]; omega",
        ),
        TheoremSpec(
            problem_id="nat_12",
            domain="nat_induction",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem nat_12 (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n",
            initial_attempt="by exact bogus_pow_add",
            reference_proof="by exact Nat.pow_add a m n",
        ),
        # =====================================================================
        # Domain 3: Divisibility & Modular Number Theory (7 train, 5 test = 12)
        # =====================================================================
        TheoremSpec(
            problem_id="nt_01",
            domain="number_theory",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem nt_01 (a : Nat) : a ∣ a",
            initial_attempt="by exact Nat.dvd_refl a",
            reference_proof="by exact Nat.dvd_refl a",
        ),
        TheoremSpec(
            problem_id="nt_02",
            domain="number_theory",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem nt_02 (n : Nat) : (2 * n + 1) % 2 = 1",
            initial_attempt="by rfl",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="nt_03",
            domain="number_theory",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_03 (a b c : Nat) (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c",
            initial_attempt="by simp",
            reference_proof="by exact Nat.dvd_trans h1 h2",
        ),
        TheoremSpec(
            problem_id="nt_04",
            domain="number_theory",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_04 (a b c : Nat) (h1 : a ∣ b) (h2 : a ∣ c) : a ∣ b + c",
            initial_attempt="by omega",
            reference_proof="by exact Nat.dvd_add h1 h2",
        ),
        TheoremSpec(
            problem_id="nt_05",
            domain="number_theory",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_05 (a b c : Nat) (h : a ∣ b) : a ∣ b * c",
            initial_attempt="by exact wrong_dvd_mul",
            reference_proof="by exact Nat.dvd_mul_right_of_dvd h c",
        ),
        TheoremSpec(
            problem_id="nt_06",
            domain="number_theory",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_06 (n : Nat) : 2 ∣ n * (n + 1)",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => exact ⟨0, rfl⟩ | succ n ih => rcases ih with ⟨k, hk⟩; refine ⟨k + n + 1, ?_⟩; simp [Nat.mul_add, Nat.add_mul] at hk ⊢; omega",
        ),
        TheoremSpec(
            problem_id="nt_07",
            domain="number_theory",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_07 (a b : Nat) : b * (a / b) + a % b = a",
            initial_attempt="by rfl",
            reference_proof="by exact Nat.div_add_mod a b",
        ),
        TheoremSpec(
            problem_id="nt_08",
            domain="number_theory",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem nt_08 (n : Nat) : n % 2 = 0 ∨ n % 2 = 1",
            initial_attempt="by omega",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="nt_09",
            domain="number_theory",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_09 (a b c : Nat) (h : a ∣ b) : a ∣ c * b",
            initial_attempt="by simp",
            reference_proof="by exact Nat.dvd_mul_left_of_dvd h c",
        ),
        TheoremSpec(
            problem_id="nt_10",
            domain="number_theory",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_10 (a b m : Nat) (h : a % m = b % m) (c : Nat) : (a + c) % m = (b + c) % m",
            initial_attempt="by omega",
            reference_proof="by rw [Nat.add_mod, h, ← Nat.add_mod]",
        ),
        TheoremSpec(
            problem_id="nt_11",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_11 (n : Nat) : 2 ∣ n * n + n",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => exact ⟨0, rfl⟩ | succ n ih => rcases ih with ⟨k, hk⟩; refine ⟨k + n + 1, ?_⟩; simp [Nat.mul_add, Nat.add_mul] at hk ⊢; omega",
        ),
        TheoremSpec(
            problem_id="nt_12",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_12 (n : Nat) : n * n % 4 = 0 ∨ n * n % 4 = 1",
            initial_attempt="by omega",
            reference_proof="by\n  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega\n  rcases hr with hr | hr | hr | hr <;> (rw [Nat.mul_mod, hr]; decide)",
        ),
        # =====================================================================
        # Domain 4: List & Data-Structure Verification (7 train, 5 test = 12)
        # =====================================================================
        TheoremSpec(
            problem_id="ds_01",
            domain="list_ds",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ds_01 (xs : List Nat) : [] ++ xs = xs",
            initial_attempt="by rfl",
            reference_proof="by rfl",
        ),
        TheoremSpec(
            problem_id="ds_02",
            domain="list_ds",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ds_02 (xs : List Nat) : xs ++ [] = xs",
            initial_attempt="by rfl",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_03",
            domain="list_ds",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ds_03 (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length",
            initial_attempt="by rfl",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_04",
            domain="list_ds",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ds_04 (xs : List Nat) : xs.reverse.length = xs.length",
            initial_attempt="by rfl",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_05",
            domain="list_ds",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_LIST,
            theorem_header="theorem ds_05 (xs ys : List Nat) : sumList (xs ++ ys) = sumList xs + sumList ys",
            initial_attempt="by simp [sumList]",
            reference_proof="by induction xs with | nil => simp [sumList] | cons x xs ih => simp [sumList, ih, Nat.add_assoc]",
        ),
        TheoremSpec(
            problem_id="ds_06",
            domain="list_ds",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_MY_TREE,
            theorem_header="theorem ds_06 {α : Type} (t : MyTree α) : t.mirror.mirror = t",
            initial_attempt="by rfl",
            reference_proof="by induction t with | leaf => rfl | node _ _ _ ihl ihr => simp [MyTree.mirror, ihl, ihr]",
        ),
        TheoremSpec(
            problem_id="ds_07",
            domain="list_ds",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ds_07 (xs : List Nat) (p : Nat → Bool) : (xs.filter p).length ≤ xs.length",
            initial_attempt="by omega",
            reference_proof="by exact List.length_filter_le p xs",
        ),
        TheoremSpec(
            problem_id="ds_08",
            domain="list_ds",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem ds_08 (xs : List Nat) (f : Nat → Nat) : (xs.map f).length = xs.length",
            initial_attempt="by simp",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_09",
            domain="list_ds",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem ds_09 (xs ys : List Nat) (f : Nat → Nat) : (xs ++ ys).map f = xs.map f ++ ys.map f",
            initial_attempt="by rfl",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_10",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_MY_TREE_SIZE,
            theorem_header="theorem ds_10 {α : Type} (t : MyTree α) : t.mirror.size = t.size",
            initial_attempt="by simp [MyTree.mirror, MyTree.size]",
            reference_proof="by induction t with | leaf => rfl | node _ _ _ ihl ihr => simp [MyTree.mirror, MyTree.size, ihl, ihr]; omega",
        ),
        TheoremSpec(
            problem_id="ds_11",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_REV_ACC,
            theorem_header="theorem ds_11 (xs acc : List Nat) : (revAcc xs acc).length = xs.length + acc.length",
            initial_attempt="by simp [revAcc]",
            reference_proof="by induction xs generalizing acc with | nil => simp [revAcc] | cons x xs ih => simp [revAcc, ih]; omega",
        ),
        TheoremSpec(
            problem_id="ds_12",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_MAP_DOUBLE,
            theorem_header="theorem ds_12 (xs : List Nat) : sumList (mapDouble xs) = 2 * sumList xs",
            initial_attempt="by omega",
            reference_proof="by induction xs with | nil => simp [mapDouble, sumList] | cons x xs ih => simp [mapDouble, sumList, ih]; omega",
        ),
        # =====================================================================
        # Domain 5: Order & Inequality Reasoning (7 train, 5 OOD test = 12)
        # =====================================================================
        TheoremSpec(
            problem_id="ord_01",
            domain="order_ineq",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_01 (a : Nat) : a ≤ a",
            initial_attempt="by exact Nat.le_refl a",
            reference_proof="by exact Nat.le_refl a",
        ),
        TheoremSpec(
            problem_id="ord_02",
            domain="order_ineq",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_02 (a b c : Nat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c",
            initial_attempt="by rfl",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_03",
            domain="order_ineq",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_03 (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d",
            initial_attempt="by exact bogus_add_le",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_04",
            domain="order_ineq",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ord_04 (a b : Nat) : min a b + max a b = a + b",
            initial_attempt="by rfl",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_05",
            domain="order_ineq",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ord_05 (a b c : Nat) (h : a ≤ b) : c * a ≤ c * b",
            initial_attempt="by omega",
            reference_proof="by exact Nat.mul_le_mul_left c h",
        ),
        TheoremSpec(
            problem_id="ord_06",
            domain="order_ineq",
            split="train",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_06 (a b : Nat) (h : a ≤ b) : a + (b - a) = b",
            initial_attempt="by rfl",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_07",
            domain="order_ineq",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_07 (a b : Nat) : 2 * a * b ≤ a * a + b * b",
            initial_attempt="by omega",
            reference_proof="by\n  by_cases h : a ≤ b\n  · have h2 : b = a + (b - a) := by omega\n    rw [h2]; grind\n  · have h2 : a = b + (a - b) := by omega\n    rw [h2]; grind",
        ),
        TheoremSpec(
            problem_id="ord_08",
            domain="order_ineq",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_08 (a b : Nat) : min a b ≤ a",
            initial_attempt="by omega",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_09",
            domain="order_ineq",
            split="test",
            difficulty=1,
            preamble="",
            theorem_header="theorem ord_09 (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c",
            initial_attempt="by simp",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_10",
            domain="order_ineq",
            split="test",
            difficulty=2,
            preamble="",
            theorem_header="theorem ord_10 (a b : Nat) : a < b ∨ a = b ∨ b < a",
            initial_attempt="by exact missing_trichotomy",
            reference_proof="by omega",
        ),
        TheoremSpec(
            problem_id="ord_11",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_11 (a b : Nat) (h : a ≤ b) : a * a ≤ b * b",
            initial_attempt="by omega",
            reference_proof="by exact Nat.mul_le_mul h h",
        ),
        TheoremSpec(
            problem_id="ord_12",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_12 (a n : Nat) (h : 1 ≤ a) : n ≤ a * n",
            initial_attempt="by omega",
            reference_proof="by have h1 := Nat.mul_le_mul_right n h; rw [Nat.one_mul] at h1; exact h1",
        ),
    )


def get_split_theorems(split: str | None = None) -> tuple[TheoremSpec, ...]:
    """Return all 60 theorems or filter by `split` ('train' -> 36, 'test' -> 24)."""
    suite = build_60_theorem_suite()
    if split is None:
        return suite
    if split not in ("train", "test"):
        raise ValueError(f"Unknown split {split!r}; expected 'train' or 'test'")
    return tuple(t for t in suite if t.split == split)


def build_85_theorem_suite() -> tuple[TheoremSpec, ...]:
    """Return the expanded 85-theorem pure-Lean-4.36.0 benchmark (50 train, 35 OOD test).

    Extends the 60-theorem suite with 25 additional non-trivial theorems (5 per domain):
    classical & predicate logic equivalences, Faulhaber sum-of-squares, Nicomachus
    sum-of-cubes, Fermat's Little Theorem mod 3, cubic/senary divisibility, binary tree
    leaf-node theorems, tail-recursive list accumulators, AM-GM, QM-AM, and 3-variable
    Cauchy-Schwarz inequalities (all Init-only, zero Mathlib, zero sorry/axiom).
    """
    extra_25: tuple[TheoremSpec, ...] = (
        # Domain 1: Logic (+5: 3 train, 2 OOD test -> 17 total)
        TheoremSpec(
            problem_id="logic_13",
            domain="logic",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_13 (P Q R : Prop) : (P ∨ Q → R) ↔ (P → R) ∧ (Q → R)",
            initial_attempt="by rfl",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_14",
            domain="logic",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem logic_14 (P Q : Prop) : (P → Q) ↔ (¬P ∨ Q)",
            initial_attempt="by simp",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_15",
            domain="logic",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_15 (P Q R : Prop) : (P → Q → R) ↔ (P ∧ Q → R)",
            initial_attempt="by rfl",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_16",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_16 (P Q R : Prop) : P ∨ (Q ∧ R) ↔ (P ∨ Q) ∧ (P ∨ R)",
            initial_attempt="by simp",
            reference_proof="by grind",
        ),
        TheoremSpec(
            problem_id="logic_17",
            domain="logic",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem logic_17 (α : Type) (P Q : α → Prop) : (∀ x, P x → Q x) → (∃ x, P x) → (∃ x, Q x)",
            initial_attempt="by simp",
            reference_proof="by intro h hex; rcases hex with ⟨x, hx⟩; exact ⟨x, h x hx⟩",
        ),
        # Domain 2: Nat Induction & Higher-Degree Summations (+5: 3 train, 2 OOD test -> 17 total)
        TheoremSpec(
            problem_id="nat_13",
            domain="nat_induction",
            split="train",
            difficulty=2,
            preamble=_PREAMBLE_TRIPLE_NAT,
            theorem_header="theorem nat_13 (n : Nat) : tripleNat n = 3 * n",
            initial_attempt="by simp [tripleNat]",
            reference_proof="by induction n with | zero => simp [tripleNat] | succ n ih => simp [tripleNat, ih]; omega",
        ),
        TheoremSpec(
            problem_id="nat_14",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_SQ,
            theorem_header="theorem nat_14 (n : Nat) : 6 * sumSq n = n * (n + 1) * (2 * n + 1)",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => simp [sumSq] | succ n ih => simp [sumSq]; grind",
        ),
        TheoremSpec(
            problem_id="nat_15",
            domain="nat_induction",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_SUM_CUBE,
            theorem_header="theorem nat_15 (n : Nat) : 4 * sumCube n = (n * (n + 1)) * (n * (n + 1))",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => simp [sumCube] | succ n ih => simp [sumCube]; grind",
        ),
        TheoremSpec(
            problem_id="nat_16",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_POW4_SUM,
            theorem_header="theorem nat_16 (n : Nat) : 3 * pow4Sum n + 1 = 4 ^ n",
            initial_attempt="by simp [pow4Sum]",
            reference_proof="by induction n with | zero => simp [pow4Sum] | succ n ih => simp [pow4Sum, Nat.pow_succ]; omega",
        ),
        TheoremSpec(
            problem_id="nat_17",
            domain="nat_induction",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem nat_17 (n : Nat) : 2 * n + 1 ≤ 2 ^ (n + 1)",
            initial_attempt="by omega",
            reference_proof="by induction n with | zero => decide | succ n ih => simp [Nat.pow_succ] at ih ⊢; omega",
        ),
        # Domain 3: Modular Number Theory & Divisibility (+5: 3 train, 2 OOD test -> 17 total)
        TheoremSpec(
            problem_id="nt_13",
            domain="number_theory",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem nt_13 (a b m : Nat) (h : a % m = b % m) (c : Nat) : (a * c) % m = (b * c) % m",
            initial_attempt="by omega",
            reference_proof="by rw [Nat.mul_mod, h, ← Nat.mul_mod]",
        ),
        TheoremSpec(
            problem_id="nt_14",
            domain="number_theory",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_14 (n : Nat) : 3 ∣ n * (n + 1) * (n + 2)",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  rw [Nat.dvd_iff_mod_eq_zero]\n"
                "  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\n"
                "  rcases hr with hr | hr | hr <;> simp [Nat.mul_mod, Nat.add_mod, hr]"
            ),
        ),
        TheoremSpec(
            problem_id="nt_15",
            domain="number_theory",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_15 (n : Nat) : n * n % 3 = 0 ∨ n * n % 3 = 1",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\n"
                "  rcases hr with hr | hr | hr <;> (rw [Nat.mul_mod, hr]; decide)"
            ),
        ),
        TheoremSpec(
            problem_id="nt_16",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_16 (n : Nat) : (n * n * n) % 3 = n % 3",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega\n"
                "  rcases hr with hr | hr | hr <;> simp [Nat.mul_mod, hr]"
            ),
        ),
        TheoremSpec(
            problem_id="nt_17",
            domain="number_theory",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem nt_17 (n : Nat) : 6 ∣ n * (n + 1) * (2 * n + 1)",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  rw [Nat.dvd_iff_mod_eq_zero]\n"
                "  have hr : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega\n"
                "  rcases hr with hr | hr | hr | hr | hr | hr <;> simp [Nat.mul_mod, Nat.add_mod, hr]"
            ),
        ),
        # Domain 4: Lists, Tail Recursion & Binary Trees (+5: 3 train, 2 OOD test -> 17 total)
        TheoremSpec(
            problem_id="ds_13",
            domain="list_ds",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ds_13 (xs ys zs : List Nat) : (xs ++ ys) ++ zs = xs ++ (ys ++ zs)",
            initial_attempt="by rfl",
            reference_proof="by simp",
        ),
        TheoremSpec(
            problem_id="ds_14",
            domain="list_ds",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_MAP_ADD1,
            theorem_header="theorem ds_14 (xs : List Nat) : sumList (mapAdd1 xs) = sumList xs + xs.length",
            initial_attempt="by omega",
            reference_proof="by induction xs with | nil => simp [mapAdd1, sumList] | cons _ _ ih => simp [mapAdd1, sumList, ih]; omega",
        ),
        TheoremSpec(
            problem_id="ds_15",
            domain="list_ds",
            split="train",
            difficulty=3,
            preamble=_PREAMBLE_MY_TREE_LEAVES_SIZE,
            theorem_header="theorem ds_15 {α : Type} (t : MyTree α) : t.leaves = t.size + 1",
            initial_attempt="by simp [MyTree.leaves, MyTree.size]",
            reference_proof="by induction t with | leaf => simp [MyTree.size, MyTree.leaves] | node _ _ _ ih0 ih1 => simp [MyTree.size, MyTree.leaves, ih0, ih1]; omega",
        ),
        TheoremSpec(
            problem_id="ds_16",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_MY_TREE_MIRROR_LEAVES,
            theorem_header="theorem ds_16 {α : Type} (t : MyTree α) : t.mirror.leaves = t.leaves",
            initial_attempt="by rfl",
            reference_proof="by induction t with | leaf => simp [MyTree.mirror, MyTree.leaves] | node _ _ _ ih0 ih1 => simp [MyTree.mirror, MyTree.leaves, ih0, ih1]; omega",
        ),
        TheoremSpec(
            problem_id="ds_17",
            domain="list_ds",
            split="test",
            difficulty=3,
            preamble=_PREAMBLE_SUM_ACC,
            theorem_header="theorem ds_17 (xs : List Nat) (acc : Nat) : sumAcc xs acc = sumList xs + acc",
            initial_attempt="by simp [sumAcc, sumList]",
            reference_proof="by induction xs generalizing acc with | nil => simp [sumAcc, sumList] | cons _ _ ih => simp [sumAcc, sumList, ih]; omega",
        ),
        # Domain 5: Non-Linear Algebraic Inequalities (+5: 2 train, 3 OOD test -> 17 total)
        TheoremSpec(
            problem_id="ord_13",
            domain="order_ineq",
            split="train",
            difficulty=2,
            preamble="",
            theorem_header="theorem ord_13 (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c",
            initial_attempt="by omega",
            reference_proof="by exact Nat.mul_le_mul_right c h",
        ),
        TheoremSpec(
            problem_id="ord_14",
            domain="order_ineq",
            split="train",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_14 (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d",
            initial_attempt="by omega",
            reference_proof="by exact Nat.mul_le_mul h1 h2",
        ),
        TheoremSpec(
            problem_id="ord_15",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_15 (a b : Nat) : 4 * a * b ≤ (a + b) * (a + b)",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  by_cases h : a ≤ b\n"
                "  · have h2 : b = a + (b - a) := by omega\n    rw [h2]; grind\n"
                "  · have h2 : a = b + (a - b) := by omega\n    rw [h2]; grind"
            ),
        ),
        TheoremSpec(
            problem_id="ord_16",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_16 (a b c : Nat) : a * b + b * c + c * a ≤ a * a + b * b + c * c",
            initial_attempt="by omega",
            reference_proof=(
                "by\n"
                "  have h1 : 2 * (a * b) ≤ a * a + b * b := by\n"
                "    by_cases h : a ≤ b\n"
                "    · have hd : b = a + (b - a) := by omega\n      rw [hd]; grind\n"
                "    · have hd : a = b + (a - b) := by omega\n      rw [hd]; grind\n"
                "  have h2 : 2 * (b * c) ≤ b * b + c * c := by\n"
                "    by_cases h : b ≤ c\n"
                "    · have hd : c = b + (c - b) := by omega\n      rw [hd]; grind\n"
                "    · have hd : b = c + (b - c) := by omega\n      rw [hd]; grind\n"
                "  have h3 : 2 * (c * a) ≤ c * c + a * a := by\n"
                "    by_cases h : c ≤ a\n"
                "    · have hd : a = c + (a - c) := by omega\n      rw [hd]; grind\n"
                "    · have hd : c = a + (c - a) := by omega\n      rw [hd]; grind\n"
                "  omega"
            ),
        ),
        TheoremSpec(
            problem_id="ord_17",
            domain="order_ineq",
            split="test",
            difficulty=3,
            preamble="",
            theorem_header="theorem ord_17 (a b : Nat) : (a + b) * (a + b) ≤ 2 * (a * a + b * b)",
            initial_attempt="by omega",
            reference_proof=(
                "by\n  by_cases h : a ≤ b\n"
                "  · have h2 : b = a + (b - a) := by omega\n    rw [h2]; grind\n"
                "  · have h2 : a = b + (a - b) := by omega\n    rw [h2]; grind"
            ),
        ),
    )
    return build_60_theorem_suite() + extra_25


def get_split_theorems_85(split: str | None = None) -> tuple[TheoremSpec, ...]:
    """Return all 85 theorems or filter by `split` ('train' -> 50, 'test' -> 35)."""
    suite = build_85_theorem_suite()
    if split is None:
        return suite
    if split not in ("train", "test"):
        raise ValueError(f"Unknown split {split!r}; expected 'train' or 'test'")
    return tuple(t for t in suite if t.split == split)
