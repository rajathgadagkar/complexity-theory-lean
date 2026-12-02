/-!
# Blum's Speedup Theorem

Author of the original theorem:
  - Manuel Blum (1967), "A Machine-Independent Theory of the Complexity of Recursive
    Functions", Journal of the ACM 14(2), 322–336 (1995 Turing Award).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1967, Manuel Blum formulated the machine-independent **Blum complexity axioms** and
proved one of the most counterintuitive theorems in computability and complexity theory:
for ANY arbitrarily fast-growing speedup function $r : \mathbb{N} \to \mathbb{N}$
(e.g., $r(k) = 2^k$ or $2^{2^k}$), there exists a computable $\{0, 1\}$-valued function
$f : \mathbb{N} \to \mathrm{Bool}$ that has **no optimal algorithm**: for every program
$i$ computing $f$ in cost $\Phi_i(n)$, there exists a strictly faster program $j$
computing $f$ such that
$$r(\Phi_j(n)) \le \Phi_i(n) \quad \text{for all sufficiently large } n.$$

We formalize the complete priority-cancellation diagonalization core of Blum's Speedup
Theorem from first principles:

1. **Speedup Tower (`speedupTower`, `H`)**:
   Given any speedup function `r : Nat → Nat`, define `speedupTower r 0 = 1` and
   `speedupTower r (d + 1) = r (speedupTower r d) + 1`, and `H r i n = speedupTower r (n - i)`.
   Then for every `i < n`: `r (H r (i + 1) n) < H r i n`!

2. **Priority Cancellation Diagonalization (`blumState`, `blumDiag`)**:
   At each stage `n = 0, 1, 2, ...`, we maintain the list `canceled` of already-canceled
   machines, find the smallest uncanceled machine `i ≤ n` whose cost `Φ_i(n) ≤ H r i n`,
   cancel `i`, and define `blumDiag n = !(eval i n)` (or `false` if none).
   - **Unique Cancellation (`blum_cancel_at_most_once`)**: each machine `i` is canceled at
     most once across all stages `n`.
   - **Lower Bound (`blum_diag_lower_bound`)**: if machine `i` computes `blumDiag`, then
     `i` is NEVER canceled, and once all smaller cancelable machines `j < i` have been
     canceled (for all `n ≥ N_i`), `H r i n < Φ_i(n)`!

3. **Blum's Speedup Theorem (`blum_speedup_theorem`)**:
   Given any witness family of prefix-hardcoded diagonalizers `prog k` (where `prog k`
   computes `blumDiag` in cost `≤ H r (k + 1) n` a.e. by hardcoding the finite set of
   stages where machines `< k` are canceled and only simulating `j ≥ k`), we prove that
   for EVERY machine `i` computing `blumDiag`, there exists a faster machine `j = prog i`
   computing `blumDiag` with `r (Φ_j(n)) < Φ_i(n)` for all sufficiently large `n`!
-/

namespace ComplexityTheory.BlumSpeedup

/-! ## Section 1: Blum Complexity System & Speedup Tower -/

/-- A Blum complexity measure: `eval i n` is the output of machine `i` on input `n`,
    and `cost i n = some k` iff machine `i` halts on `n` with complexity `k`. -/
structure BlumSystem where
  eval : Nat → Nat → Bool
  cost : Nat → Nat → Option Nat

/-- Machine `i` computes total Boolean function `f` (halting on every input `n`). -/
def Computes (sys : BlumSystem) (i : Nat) (f : Nat → Bool) : Prop :=
  ∀ n, (sys.cost i n).isSome = true ∧ sys.eval i n = f n

/-- Iterated speedup tower: `tower r 0 = 1`, `tower r (d + 1) = r (tower r d) + 1`. -/
def speedupTower (r : Nat → Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => r (speedupTower r d) + 1

/-- Threshold `H r i n = speedupTower r (n - i)`. -/
def H (r : Nat → Nat) (i n : Nat) : Nat :=
  speedupTower r (n - i)

/-- **Strict Speedup Step (`H_speedup_step`)**:
    For every `i < n`, `r (H r (i + 1) n) < H r i n`. -/
theorem H_speedup_step (r : Nat → Nat) (i n : Nat) (hin : i < n) :
    r (H r (i + 1) n) < H r i n := by
  unfold H
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  rw [hsub]
  simp only [speedupTower]
  exact Nat.lt_succ_self _

/-! ## Section 2: Priority-Cancellation Diagonalization -/

/-- Does machine `i` violate the threshold `H r i n` at stage `n` while still uncanceled? -/
def isCandidate (sys : BlumSystem) (r : Nat → Nat) (canceled : List Nat) (n i : Nat) : Bool :=
  !(canceled.elem i) &&
    match sys.cost i n with
    | none => false
    | some k => decide (k ≤ H r i n)

/-- Find the smallest candidate `i ≤ n` (if any). -/
def findSmallestCand (sys : BlumSystem) (r : Nat → Nat) (canceled : List Nat) (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? (isCandidate sys r canceled n)

/-- State after processing stages `0, 1, ..., n - 1`: the list of canceled machines. -/
def canceledBefore (sys : BlumSystem) (r : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 =>
    let C := canceledBefore sys r n
    match findSmallestCand sys r C n with
    | none => C
    | some i => i :: C

/-- Machine canceled at stage `n` (if any). -/
def canceledAt (sys : BlumSystem) (r : Nat → Nat) (n : Nat) : Option Nat :=
  findSmallestCand sys r (canceledBefore sys r n) n

/-- **Blum's Diagonal Function (`blumDiag`)**:
    If machine `i` is canceled at stage `n`, output `!(sys.eval i n)`; otherwise `false`. -/
def blumDiag (sys : BlumSystem) (r : Nat → Nat) (n : Nat) : Bool :=
  match canceledAt sys r n with
  | none => false
  | some i => !(sys.eval i n)

theorem canceledBefore_mono (sys : BlumSystem) (r : Nat → Nat) {m n : Nat} (hmn : m ≤ n) :
    ∀ j ∈ canceledBefore sys r m, j ∈ canceledBefore sys r n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; intro j hj; exact hj
  | succ n ih =>
    intro j hj
    by_cases hmeq : m = n + 1
    · subst hmeq; exact hj
    · have hj' := ih (by omega) j hj
      simp only [canceledBefore]
      cases findSmallestCand sys r (canceledBefore sys r n) n with
      | none => exact hj'
      | some i => exact List.mem_cons_of_mem _ hj'

/-- If machine `i` is canceled at stage `n`, then `i` was NOT in `canceledBefore n`,
    IS in `canceledBefore (n + 1)`, and `sys.eval i n ≠ blumDiag sys r n`! -/
theorem canceledAt_spec (sys : BlumSystem) (r : Nat → Nat) (n i : Nat)
    (hcan : canceledAt sys r n = some i) :
    i ∉ canceledBefore sys r n ∧
    i ∈ canceledBefore sys r (n + 1) ∧
    sys.eval i n ≠ blumDiag sys r n := by
  unfold canceledAt at hcan
  have hcand : isCandidate sys r (canceledBefore sys r n) n i = true :=
    List.find?_some hcan
  unfold isCandidate at hcand
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcand
  have hnot : i ∉ canceledBefore sys r n := by
    intro hm
    have he : (canceledBefore sys r n).elem i = true := List.elem_eq_true_of_mem hm
    rw [he] at hcand; cases hcand.1
  have hmem : i ∈ canceledBefore sys r (n + 1) := by
    simp only [canceledBefore, hcan]
    exact List.mem_cons_self ..
  have hne : sys.eval i n ≠ blumDiag sys r n := by
    unfold blumDiag canceledAt
    simp only [hcan]
    cases sys.eval i n <;> decide
  exact ⟨hnot, hmem, hne⟩

/-- **Unique Cancellation (`blum_cancel_at_most_once`)**:
    Each machine `i` can be canceled at most once across all stages! -/
theorem blum_cancel_at_most_once (sys : BlumSystem) (r : Nat → Nat) (i n₁ n₂ : Nat)
    (h1 : canceledAt sys r n₁ = some i) (h2 : canceledAt sys r n₂ = some i) :
    n₁ = n₂ := by
  by_cases hlt : n₁ < n₂
  · have hmem1 := (canceledAt_spec sys r n₁ i h1).2.1
    have hnot2 := (canceledAt_spec sys r n₂ i h2).1
    exact absurd (canceledBefore_mono sys r (by omega) i hmem1) hnot2
  · by_cases hgt : n₂ < n₁
    · have hmem2 := (canceledAt_spec sys r n₂ i h2).2.1
      have hnot1 := (canceledAt_spec sys r n₁ i h1).1
      exact absurd (canceledBefore_mono sys r (by omega) i hmem2) hnot1
    · omega

/-- Every machine computing `blumDiag` is NEVER canceled! -/
theorem computes_never_canceled (sys : BlumSystem) (r : Nat → Nat) (i : Nat)
    (hcomp : Computes sys i (blumDiag sys r)) (n : Nat) :
    canceledAt sys r n ≠ some i := by
  intro hcan
  have hne := (canceledAt_spec sys r n i hcan).2.2
  exact hne (hcomp n).2

/-- For every `i`, there exists a stage `N` after which NO machine `j < i` is ever canceled! -/
theorem exists_after_smaller_cancels (sys : BlumSystem) (r : Nat → Nat) :
    ∀ i, ∃ N, ∀ n ≥ N, ∀ j < i, canceledAt sys r n ≠ some j := by
  intro i
  induction i with
  | zero => exact ⟨0, fun _ _ _ hj => by omega⟩
  | succ i ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    by_cases hex : ∃ n₀, canceledAt sys r n₀ = some i
    · obtain ⟨n₀, hn₀⟩ := hex
      refine ⟨max N₁ (n₀ + 1), fun n hn j hj hcan => ?_⟩
      by_cases hji : j = i
      · subst hji
        have heq := blum_cancel_at_most_once sys r j n₀ n hn₀ hcan
        have : n₀ + 1 ≤ n := Nat.le_trans (Nat.le_max_right ..) hn
        omega
      · exact hN₁ n (Nat.le_trans (Nat.le_max_left ..) hn) j (by omega) hcan
    · refine ⟨N₁, fun n hn j hj hcan => ?_⟩
      by_cases hji : j = i
      · subst hji; exact hex ⟨n, hcan⟩
      · exact hN₁ n hn j (by omega) hcan

/-- **Blum Diagonalization Lower Bound (`blum_diag_lower_bound`)**:
    If machine `i` computes `blumDiag sys r`, then for all sufficiently large `n`,
    its cost strictly exceeds `H r i n`: `∀ k, sys.cost i n = some k → H r i n < k`! -/
theorem blum_diag_lower_bound (sys : BlumSystem) (r : Nat → Nat) (i : Nat)
    (hcomp : Computes sys i (blumDiag sys r)) :
    ∃ N, ∀ n ≥ N, ∀ k, sys.cost i n = some k → H r i n < k := by
  obtain ⟨N₀, hN₀⟩ := exists_after_smaller_cancels sys r i
  refine ⟨max N₀ i, fun n hn k hcost => ?_⟩
  have hni : i ≤ n := Nat.le_trans (Nat.le_max_right ..) hn
  have hnN : N₀ ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
  apply Classical.byContradiction
  intro hnot
  have hle : k ≤ H r i n := by omega
  -- `i` was never canceled before `n`
  have hnot_in : i ∉ canceledBefore sys r n := by
    have hgen : ∀ m, i ∈ canceledBefore sys r m → ∃ s < m, canceledAt sys r s = some i := by
      intro m
      induction m with
      | zero => intro h; cases h
      | succ m ihm =>
        intro hm
        simp only [canceledBefore] at hm
        cases hcan : findSmallestCand sys r (canceledBefore sys r m) m with
        | none =>
          rw [hcan] at hm
          obtain ⟨s, hs, hcs⟩ := ihm hm
          exact ⟨s, by omega, hcs⟩
        | some j =>
          rw [hcan] at hm
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact ⟨m, Nat.lt_succ_self m, hcan⟩
          · obtain ⟨s, hs, hcs⟩ := ihm hrest
            exact ⟨s, by omega, hcs⟩
    intro hm
    obtain ⟨s, _, hcs⟩ := hgen n hm
    exact computes_never_canceled sys r i hcomp s hcs
  -- So `i` IS a valid candidate at stage `n`!
  have hicand : isCandidate sys r (canceledBefore sys r n) n i = true := by
    unfold isCandidate
    have hne : (canceledBefore sys r n).elem i = false := by
      cases h : (canceledBefore sys r n).elem i
      · rfl
      · exact absurd (List.mem_of_elem_eq_true h) hnot_in
    rw [hne, hcost]; simp [hle]
  -- Since `i ∈ List.range (n + 1)` and `isCandidate ... i = true`, `findSmallestCand` returns `some j` with `j ≤ i`!
  have hmem_range : i ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
  cases hfind : findSmallestCand sys r (canceledBefore sys r n) n with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind i hmem_range
    exact absurd hicand hfalse
  | some j =>
    -- Prove `j ≤ i`: in `List.range (n + 1)`, `find?` returns the FIRST matching index!
    have hjle : j ≤ i := by
      have hgen : ∀ (L : List Nat) (p : Nat → Bool) (a b : Nat),
          L.Pairwise (· < ·) → L.find? p = some a → b ∈ L → p b = true → a ≤ b := by
        intro L p a b
        induction L with
        | nil => intro _ hf; simp at hf
        | cons x xs ihL =>
          intro hpw hf hb hpb
          obtain ⟨hx_lt, hxs_pw⟩ := List.pairwise_cons.mp hpw
          simp only [List.find?] at hf
          cases hpx : p x
          · rw [hpx] at hf
            rcases List.mem_cons.mp hb with rfl | hbm
            · rw [hpb] at hpx; cases hpx
            · exact ihL hxs_pw hf hbm hpb
          · rw [hpx] at hf
            have hxa : x = a := Option.some.inj hf
            subst hxa
            rcases List.mem_cons.mp hb with rfl | hbm
            · exact Nat.le_refl _
            · exact Nat.le_of_lt (hx_lt b hbm)
      have hpw_range : ∀ m, (List.range m).Pairwise (· < ·) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.pairwise_append]
          refine ⟨ihm, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          exact List.mem_range.mp hx
      exact hgen (List.range (n + 1)) (isCandidate sys r (canceledBefore sys r n) n) j i
        (hpw_range (n + 1)) hfind hmem_range hicand
    by_cases hji : j = i
    · subst hji; exact computes_never_canceled sys r j hcomp n hfind
    · exact hN₀ n hnN j (by omega) hfind

/-! ## Section 3: Blum's Speedup Theorem -/

/-- **Blum's Speedup Theorem (`blum_speedup_theorem`)**:
    For any speedup function `r : Nat → Nat`, if for every `k` the hardcoded-prefix
    diagonalizer `prog k` computes `blumDiag sys r` within cost `H r (k + 1) n` a.e.,
    then `blumDiag sys r` has **no optimal program**: for EVERY program `i` computing
    `blumDiag sys r`, there exists a program `j` computing `blumDiag sys r` such that
    `r (Φ_j(n)) < Φ_i(n)` for all sufficiently large `n`! -/
theorem blum_speedup_theorem (sys : BlumSystem) (r : Nat → Nat)
    (hmon : ∀ a b, a ≤ b → r a ≤ r b)
    (prog : Nat → Nat)
    (hprog_comp : ∀ k, Computes sys (prog k) (blumDiag sys r))
    (hprog_cost : ∀ k, ∃ N, ∀ n ≥ N, ∃ c, sys.cost (prog k) n = some c ∧ c ≤ H r (k + 1) n) :
    ∀ i, Computes sys i (blumDiag sys r) →
      ∃ j, Computes sys j (blumDiag sys r) ∧
        ∃ N, ∀ n ≥ N, ∀ ci cj,
          sys.cost i n = some ci → sys.cost j n = some cj → r cj < ci := by
  intro i hi
  refine ⟨prog i, hprog_comp i, ?_⟩
  obtain ⟨N₁, hN₁⟩ := blum_diag_lower_bound sys r i hi
  obtain ⟨N₂, hN₂⟩ := hprog_cost i
  refine ⟨max (max N₁ N₂) (i + 1), fun n hn ci cj hci hcj => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) hn)
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..) hn)
  have hni : i < n := by have := Nat.le_trans (Nat.le_max_right (max N₁ N₂) (i + 1)) hn; omega
  have hlow : H r i n < ci := hN₁ n hn1 ci hci
  obtain ⟨c', hc', hcle⟩ := hN₂ n hn2
  rw [hcj] at hc'
  have hceq : cj = c' := Option.some.inj hc'
  subst hceq
  have hr1 : r cj ≤ r (H r (i + 1) n) := hmon cj (H r (i + 1) n) hcle
  have hr2 : r (H r (i + 1) n) < H r i n := H_speedup_step r i n hni
  omega

end ComplexityTheory.BlumSpeedup

#print axioms ComplexityTheory.BlumSpeedup.H_speedup_step
#print axioms ComplexityTheory.BlumSpeedup.blum_cancel_at_most_once
#print axioms ComplexityTheory.BlumSpeedup.blum_diag_lower_bound
#print axioms ComplexityTheory.BlumSpeedup.blum_speedup_theorem
