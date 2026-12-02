/-!
# The Borodin–Trakhtenbrot Gap Theorem

Authors of the original theorems:
  - Boris A. Trakhtenbrot (1964), "Turing Computations with Logarithmic Delay",
    Algebra i Logika 3(4), 33–48.
  - Allan Borodin (1972), "Computational Complexity and the Existence of Complexity
    Gaps", Journal of the ACM 19(1), 158–174.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
The Time and Space Hierarchy Theorems (Theorems 07, 08, 45) require the upper bound
function $g(n)$ to be *time- or space-constructible*. The **Borodin–Trakhtenbrot Gap
Theorem** explains why this hypothesis is essential: without constructibility, there
exist arbitrarily huge *complexity gaps*!

For ANY non-decreasing blowup function $g : \mathbb{N} \to \mathbb{N}$ with $g(k) \ge k$
(e.g., $g(k) = 2^{2^k}$ or Ackermann), there exists a total bound $t : \mathbb{N} \to \mathbb{N}$
such that **no machine has runtime strictly between $t(n)$ and $g(t(n))$ on infinitely
many inputs**, and consequently:
$$\mathbf{DTIME}(t(n)) = \mathbf{DTIME}(g(t(n))).$$

We formalize the complete proof from first principles:
1. **Disjoint Iterated Blowup Intervals (`gapCand`, `gapCand_disjoint`)**:
   Define `gapCand g 0 = 1` and `gapCand g (r + 1) = g (gapCand g r) + 1`.
   The intervals `(gapCand g r, g (gapCand g r)]` are strictly ordered and pairwise disjoint.
2. **Pigeonhole Gap Existence (`exists_empty_gap_interval`)**:
   For any `n` machines `0, 1, ..., n - 1`, among the `n + 1` disjoint intervals
   `r = 0, 1, ..., n`, at least one interval contains NO halting time `steps i n`
   of any machine `i < n`.
3. **Computable Gap Function (`findGap`, `gapTime`)**:
   Explicitly searches `r = 0, ..., n` to return the gap bound `gapTime sys g n`.
4. **Borodin–Trakhtenbrot Gap Theorem (`borodin_trakhtenbrot_gap`, `dtime_gap_collapse`)**:
   For every machine `i` and every `n > i`, if `steps i n ≤ g (gapTime sys g n)` then
   already `steps i n ≤ gapTime sys g n`. Hence `DTIME(gapTime) = DTIME(g ∘ gapTime)`!
-/

namespace ComplexityTheory.GapTheorem

/-! ## Section 1: Abstract Machine Step-Counting Model & DTIME -/

/-- A machine enumeration with partial halting step counts (`none` = diverges, `some k` = halts in `k` steps)
    and output values `eval i n`. -/
structure MachineSystem where
  eval : Nat → Nat → Bool
  steps : Nat → Nat → Option Nat

/-- Machine `i` runs within time bound `T` almost everywhere (for all `n ≥ N`). -/
def RunsWithinAE (sys : MachineSystem) (i : Nat) (T : Nat → Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∃ k, sys.steps i n = some k ∧ k ≤ T n

/-- Language `L : Nat → Bool` is in `DTIME(T)` iff some machine computes `L` within time `T` a.e. -/
def InDTIME (sys : MachineSystem) (T : Nat → Nat) (L : Nat → Bool) : Prop :=
  ∃ i, (∀ n, sys.eval i n = L n) ∧ RunsWithinAE sys i T

/-! ## Section 2: Disjoint Iterated Blowup Intervals & Pigeonhole -/

/-- Candidate gap thresholds `c_0 = 1`, `c_{r+1} = g(c_r) + 1`. -/
def gapCand (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => g (gapCand g r) + 1

/-- Strict monotonicity of the disjoint intervals: if `∀ k, k ≤ g k` and `r₁ < r₂`,
    then `g (gapCand g r₁) < gapCand g r₂`. -/
theorem gapCand_disjoint (g : Nat → Nat) (hge : ∀ k, k ≤ g k) :
    ∀ r₁ r₂, r₁ < r₂ → g (gapCand g r₁) < gapCand g r₂ := by
  intro r₁ r₂ hlt
  induction r₂ with
  | zero => omega
  | succ r₂ ih =>
    by_cases heq : r₁ = r₂
    · subst heq
      simp only [gapCand]
      exact Nat.lt_succ_self _
    · have h1 := ih (by omega)
      have h2 := hge (gapCand g r₂)
      simp only [gapCand]
      omega

/-- Check whether machine `i` has halting time strictly inside `(c, g c]` on input `n`. -/
def hitsInterval (sys : MachineSystem) (g : Nat → Nat) (c n i : Nat) : Bool :=
  match sys.steps i n with
  | none => false
  | some k => decide (c < k && k ≤ g c)

/-- No machine `i < m` hits `(c, g c]` on input `n`. -/
def isEmptyInterval (sys : MachineSystem) (g : Nat → Nat) (c n m : Nat) : Bool :=
  (List.range m).all (fun i => !(hitsInterval sys g c n i))

theorem isEmptyInterval_eq_true_iff (sys : MachineSystem) (g : Nat → Nat) (c n m : Nat) :
    isEmptyInterval sys g c n m = true ↔
      ∀ i < m, ∀ k, sys.steps i n = some k → ¬(c < k ∧ k ≤ g c) := by
  unfold isEmptyInterval
  rw [List.all_eq_true]
  constructor
  · intro hall i hi k hst hband
    have h1 := hall i (List.mem_range.mpr hi)
    unfold hitsInterval at h1
    rw [hst] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true,
               decide_eq_true_eq] at h1
    exact h1 hband
  · intro hno i hi
    have hi' : i < m := List.mem_range.mp hi
    unfold hitsInterval
    cases hst : sys.steps i n with
    | none => rfl
    | some k =>
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq]
      exact hno i hi' k hst

/-- Finite pigeonhole principle on `Nat`: if `f : Nat → Nat` maps `{0, ..., m}` into `{0, ..., m - 1}`,
    then `f` is not injective (`∃ r₁ < r₂ ≤ m, f r₁ = f r₂`). -/
theorem pigeonhole_nat :
    ∀ (m : Nat) (f : Nat → Nat), (∀ r ≤ m, f r < m) →
      ∃ r₁ r₂, r₁ < r₂ ∧ r₂ ≤ m ∧ f r₁ = f r₂ := by
  intro m
  induction m with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0); omega
  | succ m ih =>
    intro f hf
    -- Check whether any `r ≤ m + 1` maps to `m`
    by_cases hlast : f (m + 1) = m
    · -- Does any `r ≤ m` also map to `m`?
      by_cases hdup : ∃ r ≤ m, f r = m
      · obtain ⟨r, hrm, hfr⟩ := hdup
        exact ⟨r, m + 1, by omega, Nat.le_refl _, by rw [hfr, hlast]⟩
      · -- Every `r ≤ m` maps into `{0, ..., m - 1}`! Apply `ih`!
        have hf' : ∀ r ≤ m, f r < m := by
          intro r hrm
          have hlt := hf r (by omega)
          have hne : f r ≠ m := fun heq => hdup ⟨r, hrm, heq⟩
          omega
        obtain ⟨r₁, r₂, h12, h2m, heq⟩ := ih f hf'
        exact ⟨r₁, r₂, h12, by omega, heq⟩
    · -- `f (m + 1) < m`. Build `f'` replacing any occurrence of `m` in `{0, ..., m}` with `f (m + 1)`!
      let f' : Nat → Nat := fun r => if f r = m then f (m + 1) else f r
      have hf' : ∀ r ≤ m, f' r < m := by
        intro r hrm
        dsimp [f']
        split
        · have := hf (m + 1) (Nat.le_refl _); omega
        · rename_i hne; have := hf r (by omega); omega
      obtain ⟨r₁, r₂, h12, h2m, heq⟩ := ih f' hf'
      dsimp [f'] at heq
      by_cases h1m : f r₁ = m
      · by_cases h2m' : f r₂ = m
        · exact ⟨r₁, r₂, h12, by omega, by rw [h1m, h2m']⟩
        · simp only [h1m, ↓reduceIte, h2m'] at heq
          exact ⟨r₂, m + 1, by omega, Nat.le_refl _, heq.symm⟩
      · by_cases h2m' : f r₂ = m
        · simp only [h1m, ↓reduceIte, h2m'] at heq
          exact ⟨r₁, m + 1, by omega, Nat.le_refl _, heq⟩
        · simp only [h1m, ↓reduceIte, h2m'] at heq
          exact ⟨r₁, r₂, h12, by omega, heq⟩

/-- **Existence of an Empty Gap Interval (`exists_empty_gap_interval`)**:
    For every `n`, among the `n + 1` disjoint intervals `(gapCand g r, g (gapCand g r)]`
    (`r ≤ n`), at least one interval contains NO halting time of any machine `i < n`! -/
theorem exists_empty_gap_interval (sys : MachineSystem) (g : Nat → Nat)
    (hge : ∀ k, k ≤ g k) (n : Nat) :
    ∃ r ≤ n, isEmptyInterval sys g (gapCand g r) n n = true := by
  apply Classical.byContradiction
  intro hno
  -- Every `r ≤ n` has some machine `i < n` hitting `(gapCand g r, g (gapCand g r)]`!
  have hhit : ∀ r ≤ n, ∃ i < n, ∃ k, sys.steps i n = some k ∧
      gapCand g r < k ∧ k ≤ g (gapCand g r) := by
    intro r hr
    have hfl : isEmptyInterval sys g (gapCand g r) n n ≠ true := fun h => hno ⟨r, hr, h⟩
    apply Classical.byContradiction
    intro hno_i
    apply hfl
    exact (isEmptyInterval_eq_true_iff sys g (gapCand g r) n n).mpr
      (fun i hi k hst hband => hno_i ⟨i, hi, k, hst, hband⟩)
  let pick : Nat → Nat := fun r =>
    if hr : r ≤ n then Classical.choose (hhit r hr) else 0
  have hpick_lt : ∀ r ≤ n, pick r < n := by
    intro r hr
    simp only [pick, hr, ↓reduceDIte]
    exact (Classical.choose_spec (hhit r hr)).1
  obtain ⟨r₁, r₂, h12, h2n, heq⟩ := pigeonhole_nat n pick hpick_lt
  have h1n : r₁ ≤ n := by omega
  have hspec1 := Classical.choose_spec (hhit r₁ h1n)
  have hspec2 := Classical.choose_spec (hhit r₂ h2n)
  have hpeq : Classical.choose (hhit r₁ h1n) = Classical.choose (hhit r₂ h2n) := by
    simpa [pick, h1n, h2n] using heq
  obtain ⟨_, k₁, hst1, _, hle1⟩ := hspec1
  obtain ⟨_, k₂, hst2, hlt2, _⟩ := hspec2
  rw [hpeq] at hst1
  rw [hst1] at hst2
  have hk : k₁ = k₂ := Option.some.inj hst2
  have hdisj := gapCand_disjoint g hge r₁ r₂ h12
  omega

/-! ## Section 3: The Borodin–Trakhtenbrot Gap Theorem -/

/-- Computably find the first empty gap index `r ≤ n` for input `n`. -/
def findGapIdx (sys : MachineSystem) (g : Nat → Nat) (n : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if isEmptyInterval sys g (gapCand g (k + 1)) n n then k + 1 else go k
  go n

private theorem findGapIdx_spec (sys : MachineSystem) (g : Nat → Nat) (n : Nat) :
    ∀ k, (∃ r ≤ k, isEmptyInterval sys g (gapCand g r) n n = true) →
      isEmptyInterval sys g (gapCand g (findGapIdx.go sys g n k)) n n = true := by
  intro k
  induction k with
  | zero =>
    rintro ⟨r, hr, hempty⟩
    have hr0 : r = 0 := by omega
    subst hr0; exact hempty
  | succ k ih =>
    intro hex
    simp only [findGapIdx.go]
    split
    · assumption
    · rename_i hnot
      apply ih
      rcases hex with ⟨r, hr, hempty⟩
      by_cases hrk : r = k + 1
      · subst hrk; exact absurd hempty hnot
      · exact ⟨r, by omega, hempty⟩

/-- The Borodin–Trakhtenbrot gap time bound `gapTime sys g n`. -/
def gapTime (sys : MachineSystem) (g : Nat → Nat) (n : Nat) : Nat :=
  gapCand g (findGapIdx sys g n)

/-- **Borodin–Trakhtenbrot Gap Property (`borodin_trakhtenbrot_gap`)**:
    For every blowup `g` (`∀ k, k ≤ g k`), every machine `i`, and every input `n > i`,
    if machine `i` halts on `n` within `g (gapTime sys g n)` steps, then it ALREADY
    halts within `gapTime sys g n` steps! -/
theorem borodin_trakhtenbrot_gap (sys : MachineSystem) (g : Nat → Nat)
    (hge : ∀ k, k ≤ g k) (i n k : Nat) (hi : i < n)
    (hst : sys.steps i n = some k) (hle : k ≤ g (gapTime sys g n)) :
    k ≤ gapTime sys g n := by
  have hempty : isEmptyInterval sys g (gapTime sys g n) n n = true :=
    findGapIdx_spec sys g n n (exists_empty_gap_interval sys g hge n)
  have hno := (isEmptyInterval_eq_true_iff sys g (gapTime sys g n) n n).mp hempty i hi k hst
  omega

/-- **Complexity Gap Collapse (`dtime_gap_collapse`)**:
    For ANY blowup function `g : Nat → Nat` with `∀ k, k ≤ g k` (e.g., `2^k`, `2^(2^k)`),
    `DTIME(gapTime sys g) = DTIME(g ∘ gapTime sys g)`! -/
theorem dtime_gap_collapse (sys : MachineSystem) (g : Nat → Nat) (hge : ∀ k, k ≤ g k)
    (L : Nat → Bool) :
    InDTIME sys (gapTime sys g) L ↔ InDTIME sys (fun n => g (gapTime sys g n)) L := by
  constructor
  · rintro ⟨i, heval, N, hrun⟩
    refine ⟨i, heval, N, fun n hn => ?_⟩
    obtain ⟨k, hst, hle⟩ := hrun n hn
    exact ⟨k, hst, Nat.le_trans hle (hge (gapTime sys g n))⟩
  · rintro ⟨i, heval, N, hrun⟩
    refine ⟨i, heval, max N (i + 1), fun n hn => ?_⟩
    have hnN : N ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
    have hni : i < n := by have := Nat.le_trans (Nat.le_max_right N (i + 1)) hn; omega
    obtain ⟨k, hst, hle⟩ := hrun n hnN
    exact ⟨k, hst, borodin_trakhtenbrot_gap sys g hge i n k hni hst hle⟩

end ComplexityTheory.GapTheorem

#print axioms ComplexityTheory.GapTheorem.gapCand_disjoint
#print axioms ComplexityTheory.GapTheorem.pigeonhole_nat
#print axioms ComplexityTheory.GapTheorem.exists_empty_gap_interval
#print axioms ComplexityTheory.GapTheorem.borodin_trakhtenbrot_gap
#print axioms ComplexityTheory.GapTheorem.dtime_gap_collapse
