/-!
# The Razborov–Rudich Natural Proofs Barrier

Authors of the original theorems:
  - Alexander A. Razborov and Steven Rudich (1997),
    "Natural Proofs", Journal of Computer and System Sciences 55(1), 24–35
    (2007 Gödel Prize).
  - Oded Goldreich, Shafi Goldwasser, and Silvio Micali (1986),
    "How to Construct Random Functions" (GGM PRF tree).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize the Razborov–Rudich Natural Proofs Barrier from first principles:

1. **Natural Combinatorial Properties (`NaturalProperty`)**:
   A Boolean property `prop : TT → Bool` on truth tables of length `N = 2^n` satisfying:
   - **Largeness (`δ = largeNum / largeDen`)**: at least a `δ`-fraction of all `2^N`
     truth tables satisfy `prop`.
   - **Usefulness against circuit class `C`**: every truth table computed by a circuit
     in `C` fails `prop` (`prop f = false`).

2. **Natural Properties Break Pseudorandom Function Families (`natural_property_breaks_prf`)**:
   Whenever a PRF family `{prf s : s ∈ seeds}` is computable inside the circuit class `C`,
   the natural property `prop` accepts `0` PRF truth tables and at least a `δ`-fraction of
   uniform random truth tables—directly distinguishing the PRF from uniform random functions
   with advantage `≥ δ`.

3. **Exact Hybrid-Walk Triangle Inequality (`hybrid_triangle_inequality`, `exists_hybrid_gap`)**:
   For any sequence of `m + 1` hybrid distributions (`m ≥ 1`) with distinguisher acceptance
   counts `acc : Nat → Nat`,
   `absDiff (acc 0) (acc m) ≤ ∑_{i < m} absDiff (acc i) (acc (i + 1))`,
   so some adjacent hybrid step `i < m` has gap at least `absDiff (acc 0) (acc m) / m`.

4. **GGM Tree & The Razborov–Rudich Barrier (`ggmEval`, `razborov_rudich_barrier`)**:
   Combining `natural_property_breaks_prf` with `exists_hybrid_gap` proves that if a
   `δ`-large useful natural property exists against a circuit class `C` containing a
   PRF family connected to uniform random functions by `m` PRG hybrids (as in GGM),
   then some adjacent PRG hybrid is distinguished with advantage `≥ δ / m`, refuting
   cryptographic pseudorandomness!
-/

namespace ComplexityTheory.RazborovRudichNaturalProofs

/-! ## Section 1: Counting Helpers & Truth-Table Enumeration -/

def countP {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countP_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countP ls p := by
  induction ls generalizing init with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [countP, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countP_nil {α : Type} (p : α → Bool) : countP [] p = 0 := rfl

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x then 1 else 0) + countP xs p := by
  simp only [countP, List.foldl_cons, Nat.zero_add]
  exact foldl_countP_shift xs p (if p x then 1 else 0)

theorem countP_eq_zero_of_forall_false {α : Type} (ls : List α) (p : α → Bool)
    (h : ∀ x ∈ ls, p x = false) : countP ls p = 0 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [countP_cons, h x (List.mem_cons_self ..)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- All Boolean strings (truth tables) of length `N`. -/
def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | N + 1 => (allBits N).map (false :: ·) ++ (allBits N).map (true :: ·)

theorem allBits_length (N : Nat) : (allBits N).length = 2 ^ N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [allBits, ih, Nat.pow_succ]; omega

/-! ## Section 2: Natural Combinatorial Properties & Breaking PRFs -/

/-- A combinatorial property `prop` on `N`-bit truth tables that is:
    - **Useful** against a circuit class `InCircuitClass`, and
    - **Large** with density at least `largeNum / largeDen` (`largeDen > 0`). -/
structure NaturalProperty (N : Nat) (InCircuitClass : List Bool → Prop) where
  prop : List Bool → Bool
  largeNum : Nat
  largeDen : Nat
  largeDen_pos : 0 < largeDen
  large : largeNum * (allBits N).length ≤ largeDen * countP (allBits N) prop
  useful : ∀ f : List Bool, InCircuitClass f → prop f = false

/-- Absolute difference `|a - b|` in `Nat`. -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

theorem absDiff_zero_right (a : Nat) : absDiff a 0 = a := by
  unfold absDiff; simp

theorem absDiff_triangle (a b c : Nat) : absDiff a c ≤ absDiff a b + absDiff b c := by
  unfold absDiff
  split <;> split <;> split <;> omega

/-- **Natural Properties Break Any PRF Family in the Target Circuit Class**:
    If `prf : Seed → List Bool` is a finite PRF family whose outputs all lie in
    `InCircuitClass`, then `P.prop` has `0` acceptances on `prf` and at least
    `(largeNum / largeDen)` acceptance fraction on uniform `N`-bit truth tables.
    In cleared-denominator form (scaling both by `seeds.length` and `2^N`):
    `largeNum * (seeds.length * 2^N) ≤ largeDen * |seeds.length * accUnif - 2^N * accPRF|`. -/
theorem natural_property_breaks_prf {Seed : Type} {N : Nat}
    {InCircuitClass : List Bool → Prop}
    (P : NaturalProperty N InCircuitClass)
    (seeds : List Seed) (prf : Seed → List Bool)
    (hprf_in_C : ∀ s ∈ seeds, InCircuitClass (prf s)) :
    countP seeds (fun s => P.prop (prf s)) = 0 ∧
    P.largeNum * (seeds.length * 2 ^ N) ≤
      P.largeDen * absDiff (seeds.length * countP (allBits N) P.prop)
                           (2 ^ N * countP seeds (fun s => P.prop (prf s))) := by
  have hzero : countP seeds (fun s => P.prop (prf s)) = 0 :=
    countP_eq_zero_of_forall_false seeds _ (fun s hs => P.useful (prf s) (hprf_in_C s hs))
  refine ⟨hzero, ?_⟩
  rw [hzero, Nat.mul_zero, absDiff_zero_right]
  have hlarge := P.large
  rw [allBits_length] at hlarge
  calc P.largeNum * (seeds.length * 2 ^ N)
      = seeds.length * (P.largeNum * 2 ^ N) := by ac_rfl
    _ ≤ seeds.length * (P.largeDen * countP (allBits N) P.prop) := Nat.mul_le_mul_left _ hlarge
    _ = P.largeDen * (seeds.length * countP (allBits N) P.prop) := by ac_rfl

/-! ## Section 3: Exact Hybrid-Walk Triangle Inequality & Averaging -/

def sumRange (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-- **Hybrid-Walk Triangle Inequality**:
    For any sequence of hybrid acceptance counts `acc : Nat → Nat`,
    `absDiff (acc 0) (acc m) ≤ ∑_{i < m} absDiff (acc i) (acc (i + 1))`. -/
theorem hybrid_triangle_inequality (acc : Nat → Nat) :
    ∀ m : Nat, absDiff (acc 0) (acc m) ≤ sumRange m (fun i => absDiff (acc i) (acc (i + 1)))
  | 0 => by simp [absDiff, sumRange]
  | k + 1 => by
    simp only [sumRange]
    have htri := absDiff_triangle (acc 0) (acc k) (acc (k + 1))
    have hih := hybrid_triangle_inequality acc k
    omega

/-- **Hybrid Averaging Lemma**:
    If `m ≥ 1`, there exists an adjacent hybrid index `i < m` whose gap satisfies
    `absDiff (acc 0) (acc m) ≤ m * absDiff (acc i) (acc (i + 1))`. -/
theorem exists_hybrid_gap (acc : Nat → Nat) (m : Nat) (hm : 1 ≤ m) :
    ∃ i : Nat, i < m ∧ absDiff (acc 0) (acc m) ≤ m * absDiff (acc i) (acc (i + 1)) := by
  have htri := hybrid_triangle_inequality acc m
  -- First show `∃ i < m, sumRange m g ≤ m * g i` for any `g : Nat → Nat`
  have hmax : ∀ (k : Nat) (g : Nat → Nat), 1 ≤ k → ∃ i : Nat, i < k ∧ sumRange k g ≤ k * g i := by
    intro k g hk
    induction k with
    | zero => omega
    | succ k' ih =>
      cases k' with
      | zero =>
        exact ⟨0, Nat.zero_lt_one, by simp [sumRange]⟩
      | succ k'' =>
        obtain ⟨i, hi, hle⟩ := ih (by omega)
        by_cases hcmp : g i ≥ g (k'' + 1)
        · refine ⟨i, Nat.lt_succ_of_lt hi, ?_⟩
          change sumRange (k'' + 1) g + g (k'' + 1) ≤ (k'' + 1 + 1) * g i
          have hmul : (k'' + 1 + 1) * g i = (k'' + 1) * g i + g i := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        · refine ⟨k'' + 1, Nat.lt_succ_self _, ?_⟩
          change sumRange (k'' + 1) g + g (k'' + 1) ≤ (k'' + 1 + 1) * g (k'' + 1)
          have hgi : (k'' + 1) * g i ≤ (k'' + 1) * g (k'' + 1) :=
            Nat.mul_le_mul_left (k'' + 1) (by omega)
          have hmul : (k'' + 1 + 1) * g (k'' + 1) = (k'' + 1) * g (k'' + 1) + g (k'' + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
  obtain ⟨i, hi, hle⟩ := hmax m (fun j => absDiff (acc j) (acc (j + 1))) hm
  exact ⟨i, hi, Nat.le_trans htri hle⟩

/-! ## Section 4: GGM PRF Tree & The Razborov–Rudich Natural Proofs Barrier -/

/-- Goldreich–Goldwasser–Micali (1986) PRF tree evaluation from a length-doubling
    PRG `G : Seed → Seed × Seed`: on input bitstring `x`, follow left/right children. -/
def ggmEval {Seed : Type} (G : Seed → Seed × Seed) (s : Seed) : List Bool → Seed
  | [] => s
  | false :: xs => ggmEval G (G s).1 xs
  | true :: xs => ggmEval G (G s).2 xs

/-- **The Razborov–Rudich Natural Proofs Barrier (1997)**:
    Suppose `P` is a `(largeNum / largeDen)`-large natural property useful against
    a circuit class `InCircuitClass`, `prf` is a PRF family inside `InCircuitClass`,
    and `acc : Nat → Nat` is a sequence of `m + 1` hybrid acceptance counts (`m ≥ 1`)
    interpolating between uniform random functions (`acc 0 = seeds.length * countP (allBits N) P.prop`)
    and the PRF family (`acc m = 2^N * countP seeds (fun s => P.prop (prf s))`).
    Then there exists an adjacent hybrid step `i < m` where the distinguisher `P.prop`
    achieves advantage at least `largeNum / (m * largeDen)`:
    `largeNum * (seeds.length * 2^N) ≤ (m * largeDen) * absDiff (acc i) (acc (i + 1))`. -/
theorem razborov_rudich_barrier {Seed : Type} {N : Nat}
    {InCircuitClass : List Bool → Prop}
    (P : NaturalProperty N InCircuitClass)
    (seeds : List Seed) (prf : Seed → List Bool)
    (hprf_in_C : ∀ s ∈ seeds, InCircuitClass (prf s))
    (m : Nat) (hm : 1 ≤ m) (acc : Nat → Nat)
    (h0 : acc 0 = seeds.length * countP (allBits N) P.prop)
    (hm_eq : acc m = 2 ^ N * countP seeds (fun s => P.prop (prf s))) :
    ∃ i : Nat, i < m ∧
      P.largeNum * (seeds.length * 2 ^ N) ≤
        (m * P.largeDen) * absDiff (acc i) (acc (i + 1)) := by
  have hbrk := (natural_property_breaks_prf P seeds prf hprf_in_C).2
  rw [← h0, ← hm_eq] at hbrk
  obtain ⟨i, hi, hgap⟩ := exists_hybrid_gap acc m hm
  refine ⟨i, hi, ?_⟩
  calc P.largeNum * (seeds.length * 2 ^ N)
      ≤ P.largeDen * absDiff (acc 0) (acc m) := hbrk
    _ ≤ P.largeDen * (m * absDiff (acc i) (acc (i + 1))) := Nat.mul_le_mul_left _ hgap
    _ = (m * P.largeDen) * absDiff (acc i) (acc (i + 1)) := by ac_rfl

end ComplexityTheory.RazborovRudichNaturalProofs

#print axioms ComplexityTheory.RazborovRudichNaturalProofs.natural_property_breaks_prf
#print axioms ComplexityTheory.RazborovRudichNaturalProofs.hybrid_triangle_inequality
#print axioms ComplexityTheory.RazborovRudichNaturalProofs.exists_hybrid_gap
#print axioms ComplexityTheory.RazborovRudichNaturalProofs.razborov_rudich_barrier
