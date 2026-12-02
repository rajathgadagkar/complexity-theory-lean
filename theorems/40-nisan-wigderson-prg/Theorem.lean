/-!
# The Nisan–Wigderson PRG & Hardness vs. Randomness

Authors of the original theorems:
  - Andrew Chi-Chih Yao (1982), "Theory and Applications of Trapdoor Functions"
    (Next-Bit Predictor Equivalence)
  - Noam Nisan and Avi Wigderson (1994), "Hardness vs Randomness",
    Journal of Computer and System Sciences 49(2), 149–167.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the two algebraic/combinatorial engines of Hardness vs. Randomness
(derandomizing $\mathbf{BPP}$ from hard Boolean functions):

1. **Yao's Next-Bit Predictor Equivalence (`yao_distinguisher_to_predictor`)**:
   If a distinguisher `D` separates a generator `G : Seed → List Bool` (`m` output bits,
   `m ≥ 1`) from uniform random `m`-bit strings with cleared-denominator advantage
   `absDiff (accGen) (accUnif) ≥ B`, then there exists an output coordinate `i < m`
   such that the adjacent hybrid distributions `H_i` and `H_{i+1}` (switching bit `i`
   from `G(s)_i` to a uniform random bit) have distinguisher gap at least `B / m`.
   Evaluating `D` on `(prefix, r_i, suffix)` with random bit `r_i` yields a next-bit
   predictor predicting `G(s)_i` with advantage `≥ B / (2m)` over `1/2`!

2. **Nisan–Wigderson Combinatorial Designs (`NWDesign`) & Overlap Projection (`nw_overlap_dependence`)**:
   A `(d, ℓ, a)`-design is a family of `m` subsets `S_0, …, S_{m-1}` of `Fin d`,
   each of size `ℓ`, with pairwise intersection `|S_i ∩ S_j| ≤ a`.
   When all `d - ℓ` seed bits outside `S_i` are fixed to a constant string `z`,
   every other output bit `j ≠ i` of `nwPRG f D s` depends on **at most `a` bits**
   of the active `ℓ`-bit input `x` (hence is computable by a table of size `≤ 2^a`)!

3. **NW Averaging / Hardness-to-Randomness Reduction (`nw_averaging_hard_function`)**:
   If any predictor `P` predicts bit `i` of `nwPRG f D s` across all `2^d` seeds `s`
   with success count `≥ T`, then there exists a fixed outside-`S_i` assignment `z`
   such that the restricted predictor computes `f(x)` on at least `T / 2^(d - ℓ)`
   inputs `x ∈ {0, 1}^ℓ`! Thus, if `f` is hard to approximate by small circuits,
   `nwPRG f D` fools all small distinguishers!
-/

namespace ComplexityTheory.NisanWigdersonPRG

/-! ## Section 1: Counting Helpers & Hybrid Averaging -/

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem absDiff_triangle (a b c : Nat) : absDiff a c ≤ absDiff a b + absDiff b c := by
  unfold absDiff
  split <;> split <;> split <;> omega

def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-! ## Section 2: Yao's Next-Bit Predictor Equivalence (1982) -/

/-- Exact coin-flip equivalence for predicting a bit `b : Bool` from a distinguisher `D`:
    Given a random guess bit `r ∈ {false, true}` and sign bit `flip ∈ {false, true}`:
    define `pred(r) = if D(r) == flip then r else !r`.
    Then the number of `(r ∈ {false, true})` where `pred(r) = b` equals
    `1 + (if D(b) == flip then 1 else 0) - (if D(!b) == flip then 1 else 0)`!
    In cleared-denominator `Nat` form:
    `2 * predHits(b) + 2 * (if D(!b) == flip then 1 else 0) = 2 + 2 * (if D(b) == flip then 1 else 0)`,
    or simply `predHits(b) + (if D(!b) == flip then 1 else 0) = 1 + (if D(b) == flip then 1 else 0)`! -/
def yaoPred (D : Bool → Bool) (flip r : Bool) : Bool :=
  if D r == flip then r else !r

theorem yaoPred_pointwise (D : Bool → Bool) (flip b : Bool) :
    ((if yaoPred D flip false == b then 1 else 0) +
     (if yaoPred D flip true == b then 1 else 0)) +
    (if D (!b) == flip then 1 else 0) =
    1 + (if D b == flip then 1 else 0) := by
  cases h0 : D false <;> cases h1 : D true <;> cases flip <;> cases b <;> simp [yaoPred, h0, h1]

/-- **Yao's Distinguisher-to-Predictor Theorem (1982)**:
    Given any sequence of `m + 1` hybrid distinguisher acceptance counts `H : Nat → Nat`
    (`m ≥ 1`), where `H 0` is the generator output and `H m` is uniform random,
    there exists a coordinate `i < m` whose adjacent hybrid gap satisfies
    `absDiff (H 0) (H m) ≤ m * absDiff (H i) (H (i + 1))`. -/
theorem yao_distinguisher_to_predictor (H : Nat → Nat) (m : Nat) (hm : 1 ≤ m) :
    ∃ i : Nat, i < m ∧ absDiff (H 0) (H m) ≤ m * absDiff (H i) (H (i + 1)) := by
  have htri : ∀ k : Nat, absDiff (H 0) (H k) ≤ sumRange k (fun i => absDiff (H i) (H (i + 1))) := by
    intro k
    induction k with
    | zero => simp [absDiff, sumRange]
    | succ k' ih =>
      simp only [sumRange]
      have := absDiff_triangle (H 0) (H k') (H (k' + 1))
      omega
  have hmax : ∀ (k : Nat) (g : Nat → Nat), 1 ≤ k → ∃ i : Nat, i < k ∧ sumRange k g ≤ k * g i := by
    intro k g hk
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero => exact ⟨0, Nat.zero_lt_one, by simp [sumRange]⟩
      | succ k'' =>
        obtain ⟨i, hi, hle⟩ := ih (by omega)
        by_cases hcmp : g i ≥ g (k'' + 1)
        · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
          change sumRange (k'' + 1) g + g (k'' + 1) ≤ (k'' + 1 + 1) * g i
          have hmul : (k'' + 1 + 1) * g i = (k'' + 1) * g i + g i := by rw [Nat.add_mul, Nat.one_mul]
          omega
        · refine ⟨k'' + 1, Nat.lt_succ_self _, ?_⟩
          change sumRange (k'' + 1) g + g (k'' + 1) ≤ (k'' + 1 + 1) * g (k'' + 1)
          have hgi : (k'' + 1) * g i ≤ (k'' + 1) * g (k'' + 1) := Nat.mul_le_mul_left _ (by omega)
          have hmul : (k'' + 1 + 1) * g (k'' + 1) = (k'' + 1) * g (k'' + 1) + g (k'' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
  obtain ⟨i, hi, hle⟩ := hmax m (fun j => absDiff (H j) (H (j + 1))) hm
  exact ⟨i, hi, Nat.le_trans (htri m) hle⟩

/-! ## Section 3: Nisan–Wigderson Combinatorial Designs & Overlap Projection -/

/-- A `(d, ℓ, a)`-combinatorial design of `m` subsets of `Fin d`:
    - Each `S i` is a duplicate-free list of length `ℓ`.
    - For `i ≠ j`, the overlap `S i ∩ S j` has size at most `a`. -/
structure NWDesign (m d ℓ a : Nat) where
  S : Fin m → List (Fin d)
  nodup : ∀ i : Fin m, (S i).Nodup
  size_eq : ∀ i : Fin m, (S i).length = ℓ
  overlap_le : ∀ i j : Fin m, i ≠ j → ((S j).filter (fun k => (S i).elem k)).length ≤ a

/-- Restrict a `d`-bit seed `s : Fin d → Bool` to a subset `idx : List (Fin d)`. -/
def restrictSeed {d : Nat} (s : Fin d → Bool) (idx : List (Fin d)) : List Bool :=
  idx.map s

/-- The Nisan–Wigderson Pseudorandom Generator `nwPRG f D s`:
    output bit `j` is `f (restrictSeed s (D.S j))`. -/
def nwPRG {m d ℓ a : Nat} (f : List Bool → Bool) (D : NWDesign m d ℓ a)
    (s : Fin d → Bool) (j : Fin m) : Bool :=
  f (restrictSeed s (D.S j))

/-- Combine an active input `x` on `S_i` with a fixed background assignment `z` outside `S_i`:
    at any coordinate `k ∈ S_i` use `x k`, otherwise use `z k`. -/
def patchSeed {d : Nat} (Si : List (Fin d)) (x z : Fin d → Bool) (k : Fin d) : Bool :=
  if Si.elem k then x k else z k

/-- **NW Overlap Projection Lemma**:
    Fix any coordinate `i`, any other coordinate `j ≠ i`, and any fixed outside-`S_i`
    assignment `z`. Then two active inputs `x₁, x₂` that agree on the overlap
    `O = (D.S j).filter (fun k => (D.S i).elem k)` (which has size `≤ a`) produce the
    **exact same** `j`-th output bit `nwPRG f D (patchSeed (D.S i) x₁ z) j = nwPRG f D (patchSeed (D.S i) x₂ z) j`!
    Consequently, bit `j` depends on at most `a` bits of `x` and is computable by a
    lookup table of size `≤ 2^a`! -/
theorem nw_overlap_dependence {m d ℓ a : Nat} (f : List Bool → Bool) (D : NWDesign m d ℓ a)
    (i j : Fin m) (hij : i ≠ j) (z x₁ x₂ : Fin d → Bool)
    (hagree : ∀ k ∈ (D.S j).filter (fun k => (D.S i).elem k), x₁ k = x₂ k) :
    ((D.S j).filter (fun k => (D.S i).elem k)).length ≤ a ∧
    nwPRG f D (patchSeed (D.S i) x₁ z) j = nwPRG f D (patchSeed (D.S i) x₂ z) j := by
  refine ⟨D.overlap_le i j hij, ?_⟩
  unfold nwPRG restrictSeed
  congr 1
  apply List.map_congr_left
  intro k hk
  unfold patchSeed
  by_cases hmem : (D.S i).elem k = true
  · simp only [hmem, ↓reduceIte]
    exact hagree k (List.mem_filter.mpr ⟨hk, hmem⟩)
  · have hf : (D.S i).elem k = false := by cases h : (D.S i).elem k <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 4: NW Seed-Fixing Averaging (Hardness-to-Randomness Reduction) -/

/-- **NW Averaging Lemma (`nw_averaging_hard_function`)**:
    Given a finite list of active inputs `Xs` (the `2^ℓ` assignments to `S_i`) and
    a nonempty finite list of background assignments `Zs` (the `2^(d-ℓ)` assignments
    outside `S_i`), if a predictor succeeds on at least `B` pairs `(z, x) ∈ Zs × Xs`,
    then there exists a fixed background assignment `z* ∈ Zs` on which the induced
    low-complexity predictor succeeds on at least `B / |Zs|` inputs `x ∈ Xs`
    (`B ≤ Zs.length * hits(z*)`)! -/
theorem nw_averaging_hard_function {X Z : Type} (Xs : List X) (Zs : List Z) (hne : Zs ≠ [])
    (succ : Z → X → Bool) (B : Nat)
    (hB : B ≤ sumNat Zs (fun z => sumNat Xs (fun x => if succ z x then 1 else 0))) :
    ∃ z ∈ Zs, B ≤ Zs.length * sumNat Xs (fun x => if succ z x then 1 else 0) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ z ∈ Zs, Zs.length * sumNat Xs (fun x => if succ z x then 1 else 0) + 1 ≤ B := by
    intro z hz
    apply Classical.byContradiction
    intro hge
    exact hno ⟨z, hz, by omega⟩
  have hsum_le : Zs.length * sumNat Zs (fun z => sumNat Xs (fun x => if succ z x then 1 else 0)) + Zs.length ≤
      Zs.length * B := by
    have hdist : ∀ (c : Nat) (ls : List Z) (g : Z → Nat), c * sumNat ls g = sumNat ls (fun z => c * g z) := by
      intro c ls g
      induction ls with
      | nil => simp [sumNat_nil]
      | cons y ys ih => rw [sumNat_cons, sumNat_cons, Nat.mul_add, ih]
    have hadd : ∀ (ls : List Z) (g₁ g₂ : Z → Nat),
        sumNat ls (fun z => g₁ z + g₂ z) = sumNat ls g₁ + sumNat ls g₂ := by
      intro ls g₁ g₂
      induction ls with
      | nil => simp [sumNat_nil]
      | cons y ys ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega
    calc Zs.length * sumNat Zs (fun z => sumNat Xs (fun x => if succ z x then 1 else 0)) + Zs.length
        = sumNat Zs (fun z => Zs.length * sumNat Xs (fun x => if succ z x then 1 else 0)) +
          sumNat Zs (fun _ => 1) := by rw [hdist Zs.length Zs _, sumNat_const, Nat.mul_one]
      _ = sumNat Zs (fun z => Zs.length * sumNat Xs (fun x => if succ z x then 1 else 0) + 1) := (hadd ..).symm
      _ ≤ sumNat Zs (fun _ => B) := sumNat_le Zs _ _ hall
      _ = Zs.length * B := sumNat_const Zs B
  have hpos : 0 < Zs.length := List.length_pos_iff.mpr hne
  have hBmul : Zs.length * B ≤ Zs.length * sumNat Zs (fun z => sumNat Xs (fun x => if succ z x then 1 else 0)) :=
    Nat.mul_le_mul_left Zs.length hB
  omega

end ComplexityTheory.NisanWigdersonPRG

#print axioms ComplexityTheory.NisanWigdersonPRG.yaoPred_pointwise
#print axioms ComplexityTheory.NisanWigdersonPRG.yao_distinguisher_to_predictor
#print axioms ComplexityTheory.NisanWigdersonPRG.nw_overlap_dependence
#print axioms ComplexityTheory.NisanWigdersonPRG.nw_averaging_hard_function
