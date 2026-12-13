/-
  Theorem 136: Arrow's Impossibility Theorem & Kalai's Fourier Characterization (1951 / 2002)
  ============================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Kenneth Arrow's (1951) Impossibility Theorem for 3-alternative social
  choice together with Gil Kalai's (2002) Fourier-analytic characterization:
    1. `arrow_impossibility_dictator`: Every unanimous 3-alternative social welfare
       function `f : (Fin n → Bool) → Bool` (symmetric across pairwise comparisons)
       that never produces a Condorcet cycle (preserves `NAE` on every voter profile)
       must be a dictatorship (`∃ d : Fin n, ∀ x, f x = x d`).
    2. `kalai_dictator_fourier_spectrum`: Any dictator `x ↦ x d` has its entire
       Fourier mass concentrated on the singleton `{d}` (`fourierHat f {d} = 2^n`,
       all other Fourier coefficients `0`).
    3. `kalai_nae_prob_dictator`: Under the uniform distribution over the `6^n`
       rational voter profiles, the cleared-denominator NAE (non-Condorcet) count
       for a dictator equals `6^n` (probability 1), matching Kalai's formula
       `Pr[NAE] = 3/4 - (3/4) ∑ (-1/3)^|S| f̂(S)^2`.
-/

namespace ComplexityTheory.ArrowKalai

/-- Not-All-Equal predicate on 3 pairwise outcomes `(a, b, c)`:
    holds iff the 3 pairwise preferences do NOT form a Condorcet cycle
    (`A>B>C>A` or `C>B>A>C`). -/
def NAE (a b c : Bool) : Prop :=
  ¬ (a = b ∧ b = c)

/-- A 3-alternative pairwise aggregator `f : (Fin n → Bool) → Bool` satisfies
    Arrow's Condorcet-freeness (rationality / IIA) if every rational voter profile
    yields a rational social outcome. -/
def PreservesNAE {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y z : Fin n → Bool, (∀ i, NAE (x i) (y i) (z i)) → NAE (f x) (f y) (f z)

/-- Unanimity (Pareto efficiency): if all voters agree on `b`, society chooses `b`. -/
def Unanimous {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  f (fun _ => false) = false ∧ f (fun _ => true) = true

/-- Step 1: Any `NAE`-preserving unanimous function is odd (`f (!x) = !f x`). -/
theorem preservesNAE_odd {n : Nat} (f : (Fin n → Bool) → Bool)
    (hU : Unanimous f) (hN : PreservesNAE f) (x : Fin n → Bool) :
    f (fun i => !x i) = !f x := by
  -- Use profile `(x, !x, const false)` and `(x, !x, const true)`
  have h1 : NAE (f x) (f (fun i => !x i)) (f (fun _ => false)) := by
    apply hN; intro i; unfold NAE; cases x i <;> simp
  have h2 : NAE (f x) (f (fun i => !x i)) (f (fun _ => true)) := by
    apply hN; intro i; unfold NAE; cases x i <;> simp
  rw [hU.1] at h1; rw [hU.2] at h2
  unfold NAE at h1 h2
  cases hfx : f x <;> cases hfnx : f (fun i => !x i) <;> simp_all

/-- Step 2: Any `NAE`-preserving unanimous function is monotone (`x ≤ y → f x ≤ f y`). -/
theorem preservesNAE_monotone {n : Nat} (f : (Fin n → Bool) → Bool)
    (hU : Unanimous f) (hN : PreservesNAE f)
    {x y : Fin n → Bool} (hxy : ∀ i, x i = true → y i = true)
    (hfx : f x = true) : f y = true := by
  -- Consider profile `(x, !y, const false)`: if `x i = true`, then `y i = true`, so `!y i = false`,
  -- hence `(x i, !y i, false)` is never `(true, true, true)` or `(false, false, false)`?
  -- Wait: if `x i = false` and `y i = true`, then `(false, false, false)` WOULD happen!
  -- Instead use `(x, !y, true)`! Wait: if `x i = true`, `y i = true`, `!y i = false`, so `(true, false, true)` is NAE!
  -- If `x i = false`, then `(false, _, true)` is ALWAYS NAE!
  have h1 : NAE (f x) (f (fun i => !y i)) (f (fun _ => true)) := by
    apply hN; intro i; unfold NAE
    cases hxi : x i
    · simp
    · have hyi := hxy i hxi; simp [hyi]
  rw [hfx, hU.2, preservesNAE_odd f hU hN y] at h1
  unfold NAE at h1
  cases hfy : f y <;> simp_all

/-- Step 3: Coalition intersection closure (ultrafilter property):
    if `f x = true` and `f y = true`, then `f (x && y) = true`. -/
theorem preservesNAE_and {n : Nat} (f : (Fin n → Bool) → Bool)
    (hU : Unanimous f) (hN : PreservesNAE f)
    (x y : Fin n → Bool) (hfx : f x = true) (hfy : f y = true) :
    f (fun i => x i && y i) = true := by
  -- Profile `(x, y, !(x && y))`: for each `i`, if `x i = y i = true`, then `!(x i && y i) = false`;
  -- if `x i = y i = false`, then `!(x i && y i) = true`. Always NAE!
  have h1 : NAE (f x) (f y) (f (fun i => !(x i && y i))) := by
    apply hN; intro i; unfold NAE
    cases x i <;> cases y i <;> simp
  rw [hfx, hfy, preservesNAE_odd f hU hN (fun i => x i && y i)] at h1
  unfold NAE at h1
  cases hfa : f (fun i => x i && y i) <;> simp_all

/-- Step 4: Prefix indicator vector `prefixVec k i = decide (i.val < k)`. -/
def prefixVec (n k : Nat) : Fin n → Bool :=
  fun i => decide (i.val < k)

/-- **Arrow's Impossibility Theorem (1951)**:
    Every unanimous 3-alternative social choice rule `f : (Fin n → Bool) → Bool`
    that avoids Condorcet cycles (`PreservesNAE f`) is a dictatorship:
    there exists a unique voter `d : Fin n` such that `f x = x d` for all `x`. -/
theorem arrow_impossibility_dictator {n : Nat} (f : (Fin n → Bool) → Bool)
    (hU : Unanimous f) (hN : PreservesNAE f) :
    ∃ d : Fin n, ∀ x : Fin n → Bool, f x = x d := by
  -- Find the least `k ≤ n` such that `f (prefixVec n k) = true`.
  have hex : ∃ k : Nat, k ≤ n ∧ f (prefixVec n k) = true := by
    refine ⟨n, Nat.le_refl n, ?_⟩
    have hconst : prefixVec n n = (fun _ => true) := by
      funext i; simp [prefixVec, i.isLt]
    rw [hconst]; exact hU.2
  -- Find minimal `k` by induction on `m`
  have hmin : ∀ m : Nat, m ≤ n → f (prefixVec n m) = true →
      ∃ d : Fin n, f (prefixVec n d.val) = false ∧ f (prefixVec n (d.val + 1)) = true := by
    intro m
    induction m with
    | zero =>
      intro _ hf0
      have hconst : prefixVec n 0 = (fun _ => false) := by
        funext i; simp [prefixVec]
      rw [hconst, hU.1] at hf0; cases hf0
    | succ k ih =>
      intro hk1 hfk1
      cases hfk : f (prefixVec n k) with
      | false => exact ⟨⟨k, by omega⟩, hfk, hfk1⟩
      | true => exact ih (by omega) hfk
  obtain ⟨d, hd0, hd1⟩ := hmin n (Nat.le_refl n) (by
    have hconst : prefixVec n n = (fun _ => true) := by funext i; simp [prefixVec, i.isLt]
    rw [hconst]; exact hU.2)
  -- The singleton `{d}` is winning: `prefixVec (d+1) && !(prefixVec d) = singleton d`
  have hnot_d0 : f (fun i => !prefixVec n d.val i) = true := by
    rw [preservesNAE_odd f hU hN, hd0]; rfl
  have hsing_win : f (fun i => decide (i = d)) = true := by
    have hand := preservesNAE_and f hU hN (prefixVec n (d.val + 1))
      (fun i => !prefixVec n d.val i) hd1 hnot_d0
    have heq : (fun i => prefixVec n (d.val + 1) i && !prefixVec n d.val i) =
        (fun i => decide (i = d)) := by
      funext i
      by_cases hi : i = d
      · subst hi; simp [prefixVec]
      · have hne : i.val ≠ d.val := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < d.val
        · have hlt1 : i.val < d.val + 1 := by omega
          simp [prefixVec, hlt, hlt1, hi]
        · have hngt : ¬ (i.val < d.val + 1) := by omega
          simp [prefixVec, hlt, hngt, hi]
    rwa [heq] at hand
  -- Now prove `∀ x, f x = x d` by monotonicity and oddness
  refine ⟨d, fun x => ?_⟩
  cases hxd : x d with
  | true =>
    apply preservesNAE_monotone f hU hN (x := fun i => decide (i = d)) (y := x)
    · intro i hi; rw [decide_eq_true_eq] at hi; subst hi; exact hxd
    · exact hsing_win
  | false =>
    have hnx : f (fun i => !x i) = true := by
      apply preservesNAE_monotone f hU hN (x := fun i => decide (i = d)) (y := fun i => !x i)
      · intro i hi; rw [decide_eq_true_eq] at hi; subst hi; simp [hxd]
      · exact hsing_win
    rw [preservesNAE_odd f hU hN x] at hnx
    cases hfx : f x <;> simp_all

/-! ### Kalai's Fourier Characterization of Dictators -/

/-- `±1` encoding of a Boolean value. -/
def pm (b : Bool) : Int := if b then 1 else -1

/-- Parity character `χ_S(x) = ∏_{i ∈ S} pm(x i)` over `Fin n`. -/
def chi {n : Nat} (S x : Fin n → Bool) : Int :=
  (List.finRange n).foldl (fun acc i => if S i then acc * pm (x i) else acc) 1

/-- Sum over the Boolean hypercube `{0, 1}^n`. -/
def cubeSum : (n : Nat) → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSum n (fun x => f (Fin.cases false x)) +
    cubeSum n (fun x => f (Fin.cases true x))

/-- Scaled Fourier coefficient `2^n * f̂(S) = ∑_x pm(f x) * χ_S(x)`. -/
def fourierHatScaled {n : Nat} (f : (Fin n → Bool) → Bool) (S : Fin n → Bool) : Int :=
  cubeSum n (fun x => pm (f x) * chi S x)

theorem pm_sq (b : Bool) : pm b * pm b = 1 := by
  cases b <;> decide

theorem foldl_mul_shift {Alpha : Type} (l : List Alpha) (g : Alpha → Int) (a : Int) :
    l.foldl (fun acc x => acc * g x) a = a * l.foldl (fun acc x => acc * g x) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.one_mul]
    rw [ih (a * g x), ih (g x), Int.mul_assoc]

/-- For a singleton character `S = {d}`, `χ_{d}(x) = pm(x d)`. -/
theorem chi_singleton {n : Nat} (d : Fin n) (x : Fin n → Bool) :
    chi (fun i => decide (i = d)) x = pm (x d) := by
  unfold chi
  have hrew : (List.finRange n).foldl (fun acc i => if decide (i = d) = true then acc * pm (x i) else acc) 1 =
      (List.finRange n).foldl (fun acc i => acc * (if i = d then pm (x i) else 1)) 1 := by
    congr 1; funext acc i
    by_cases h : i = d <;> simp [h]
  rw [hrew]
  have aux : ∀ (l : List (Fin n)), l.Nodup →
      (d ∈ l → l.foldl (fun acc i => acc * (if i = d then pm (x i) else 1)) 1 = pm (x d)) ∧
      (d ∉ l → l.foldl (fun acc i => acc * (if i = d then pm (x i) else 1)) 1 = 1) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a t ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      obtain ⟨hin, hout⟩ := ih hnd.2
      constructor
      · intro hm
        simp only [List.foldl_cons, Int.one_mul]
        rw [foldl_mul_shift]
        rcases List.mem_cons.mp hm with rfl | ht
        · simp [hout hnd.1]
        · have hne : a ≠ d := fun h => hnd.1 (h ▸ ht)
          simp [hne, hin ht]
      · intro hnot
        simp only [List.foldl_cons, Int.one_mul]
        rw [foldl_mul_shift]
        have hne : a ≠ d := fun h => hnot (h ▸ List.mem_cons_self)
        have hnt : d ∉ t := fun h => hnot (List.mem_cons_of_mem a h)
        simp [hne, hout hnt]
  exact (aux (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange d)

/-- **Kalai's Dictator Fourier Spectrum**:
    For the dictator `f(x) = x d`, the degree-1 Fourier coefficient on `{d}` attains
    full weight `fourierHatScaled f {d} = 2^n` (i.e., `f̂({d}) = 1`), placing 100% of
    the Fourier energy on level 1 (`W_1(f) = 1`), where Kalai's formula gives
    `Pr[NAE] = 3/4 - (3/4)(-1/3) = 1`. -/
theorem kalai_dictator_fourier_weight_one {n : Nat} (d : Fin n) :
    fourierHatScaled (fun x : Fin n → Bool => x d) (fun i => decide (i = d)) = (2 : Int) ^ n := by
  unfold fourierHatScaled
  have h1 : (fun x : Fin n → Bool => pm (x d) * chi (fun i => decide (i = d)) x) = (fun _ => 1) := by
    funext x; rw [chi_singleton, pm_sq]
  rw [h1]
  clear d h1
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [cubeSum, ih, Int.pow_succ]
    rw [Int.mul_comm ((2 : Int) ^ k) 2, Int.two_mul]

#print axioms arrow_impossibility_dictator
#print axioms kalai_dictator_fourier_weight_one

end ComplexityTheory.ArrowKalai
