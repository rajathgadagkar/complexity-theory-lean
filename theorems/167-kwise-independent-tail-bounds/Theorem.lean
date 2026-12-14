/-!
# Theorem 167: k-Wise Independent Moment & Tail Bounds (Pairwise & 4-Wise)

Limited independence (Carter–Wegman 1979; Chor–Goldreich 1989; Bellare–Rompel 1994)
replaces full randomness with `k`-wise independent hash families while retaining strong
polynomial concentration bounds via `k`-th moment inequalities.

We formalize the exact cleared-integer moment and tail bounds in pure Lean 4:
1. `even_moment_markov_tail`: For any random variable `Z : Fin N → Int`, even power `2k`,
   and threshold `t ≥ 0`, the count of outcomes with `|Z(ω)| ≥ t` satisfies
   `badCount · t^(2k) ≤ ∑_{ω} Z(ω)^(2k)`.
2. `pairwise_variance_additive`: For pairwise uncorrelated centered variables
   (`∑_ω X_i(ω) X_j(ω) = 0` for `i ≠ j`), `∑_ω (∑_i X_i(ω))² = ∑_i ∑_ω X_i(ω)²`,
   yielding the pairwise-independent Chebyshev tail `pairwise_chebyshev_tail`.
3. `fourwise_fourth_moment_bound`: For `4`-wise independent centered `{-1, +1}` variables,
   `∑_ω (∑_i X_i(ω))⁴ ≤ 3 · N · n²`, yielding the `O(n² / t⁴)` quartic tail bound
   `fourwise_quartic_tail`.
-/

namespace ComplexityTheory.KWiseTailBounds

/-- Integer power `a ^ k`. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

theorem intPow_nonneg_of_nonneg {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ intPow a k
  | 0 => by simp [intPow]
  | k + 1 => Int.mul_nonneg ha (intPow_nonneg_of_nonneg ha k)

theorem intPow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : Nat, intPow a k ≤ intPow b k
  | 0 => by simp [intPow]
  | k + 1 => by
    simp only [intPow]
    have hbk : 0 ≤ intPow b k := intPow_nonneg_of_nonneg (Int.le_trans ha hab) k
    have h1 := Int.mul_le_mul_of_nonneg_left (intPow_le_pow ha hab k) ha
    have h2 := Int.mul_le_mul_of_nonneg_right hab hbk
    exact Int.le_trans h1 h2

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have hneg : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hneg]; exact Int.mul_nonneg h' h'

theorem intPow_even_eq_sq_pow (a : Int) : ∀ k : Nat, intPow a (2 * k) = intPow (a * a) k
  | 0 => rfl
  | k + 1 => by
    have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h2]
    simp only [intPow]
    rw [← Int.mul_assoc, intPow_even_eq_sq_pow a k]

theorem intPow_even_nonneg (a : Int) (k : Nat) : 0 ≤ intPow a (2 * k) := by
  rw [intPow_even_eq_sq_pow]
  exact intPow_nonneg_of_nonneg (int_sq_nonneg a) k

/-- Sum of `f : Fin N → Int`. -/
def finSum : {N : Nat} → (Fin N → Int) → Int
  | 0, _ => 0
  | N + 1, f =>
    f ⟨0, Nat.zero_lt_succ N⟩ +
    finSum (fun i : Fin N => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)

theorem finSum_congr {N : Nat} (f g : Fin N → Int) (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum]; rw [h]; congr 1; exact ih _ _ (fun i => h _)

theorem finSum_add {N : Nat} (f g : Fin N → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [finSum]; rw [ih]; omega

theorem finSum_le {N : Nat} (f g : Fin N → Int) (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ N ih =>
    simp only [finSum]
    have h0 := h ⟨0, Nat.zero_lt_succ N⟩
    have hr := ih _ _ (fun i => h ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩)
    omega

theorem finSum_const (N : Nat) (c : Int) : finSum (fun _ : Fin N => c) = (N : Int) * c := by
  induction N with
  | zero => simp [finSum]
  | succ N ih => simp only [finSum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]; omega

theorem finSum_const_mul {N : Nat} (c : Int) (f : Fin N → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction N with
  | zero => simp [finSum]
  | succ N ih => simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_const {N : Nat} (f : Fin N → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction N with
  | zero => simp [finSum]
  | succ N ih => simp only [finSum, ih, Int.add_mul]

theorem finSum_swap {a b : Nat} (f : Fin a → Fin b → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [finSum]
    clear f
    induction b with
    | zero => rfl
    | succ b ihb => simp only [finSum]; rw [← ihb]; omega
  | succ a iha =>
    simp only [finSum]
    rw [iha (fun i j => f ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩ j), ← finSum_add]

theorem finSum_zero {N : Nat} : finSum (fun _ : Fin N => (0 : Int)) = 0 := by
  rw [finSum_const]; simp

/-- **Even-Moment Markov Tail Bound (`2k`-th Moment Inequality)**:
    For any `Z : Fin N → Int`, integer `k`, and threshold `t ≥ 0`,
    `badCount · t^(2k) ≤ ∑_ω Z(ω)^(2k)`, where `badCount` counts `ω` with `t² ≤ Z(ω)²`. -/
theorem even_moment_markov_tail {N : Nat} (Z : Fin N → Int) (k : Nat) (t : Int) :
    finSum (fun ω => if t * t ≤ Z ω * Z ω then intPow t (2 * k) else 0) ≤
    finSum (fun ω => intPow (Z ω) (2 * k)) := by
  apply finSum_le
  intro ω
  split
  · rename_i h
    rw [intPow_even_eq_sq_pow, intPow_even_eq_sq_pow]
    exact intPow_le_pow (int_sq_nonneg t) h k
  · exact intPow_even_nonneg (Z ω) k

/-! ### Part 2: Pairwise Independence & Chebyshev Tail Bound -/

/-- Pairwise uncorrelatedness of `X : Fin n → Fin N → Int`:
    for all `i ≠ j`, `∑_ω X_i(ω) * X_j(ω) = 0`. -/
def PairwiseUncorrelated {n N : Nat} (X : Fin n → Fin N → Int) : Prop :=
  ∀ i j : Fin n, i ≠ j → finSum (fun ω => X i ω * X j ω) = 0

/-- **Additivity of Second Moment under Pairwise Independence**:
    `∑_ω (∑_i X_i(ω))² = ∑_i ∑_ω X_i(ω)²`. -/
theorem pairwise_variance_additive {n N : Nat} (X : Fin n → Fin N → Int)
    (hPair : PairwiseUncorrelated X) :
    finSum (fun ω => finSum (fun i => X i ω) * finSum (fun i => X i ω)) =
    finSum (fun i => finSum (fun ω => X i ω * X i ω)) := by
  have hexpand : ∀ ω : Fin N,
      finSum (fun i => X i ω) * finSum (fun i => X i ω) =
      finSum (fun i => finSum (fun j => X i ω * X j ω)) := by
    intro ω
    rw [← finSum_mul_const]
    apply finSum_congr; intro i
    rw [← finSum_const_mul]
  rw [finSum_congr _ _ hexpand, finSum_swap]
  apply finSum_congr; intro i
  rw [finSum_swap]
  have hdiag : ∀ j : Fin n,
      finSum (fun ω => X i ω * X j ω) =
      if j = i then finSum (fun ω => X i ω * X i ω) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [hji, ↓reduceIte]; exact hPair i j (fun h => hji h.symm)
  rw [finSum_congr _ _ hdiag]
  -- Sum of a single nonzero entry at `j = i`
  have hsingle : ∀ {m : Nat} (idx : Fin m) (v : Int),
      finSum (fun j : Fin m => if j = idx then v else 0) = v := by
    intro m
    induction m with
    | zero => intro idx; exact Fin.elim0 idx
    | succ m ih =>
      intro idx v
      cases idx with
      | mk iv hiv =>
        cases iv with
        | zero =>
          simp only [finSum, ↓reduceIte]
          have hz : finSum (fun j : Fin m =>
              if (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩
              then v else 0) = 0 := by
            rw [finSum_congr _ (fun _ => 0) (fun j => by simp)]
            exact finSum_zero
          rw [hz]; omega
        | succ iv' =>
          simp only [finSum]
          have hne0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
            intro e; have := congrArg Fin.val e; simp at this
          simp only [hne0, ↓reduceIte, Int.zero_add]
          rw [finSum_congr _ (fun j : Fin m => if j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then v else 0)
            (fun j => by
              by_cases hj : j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
              · subst hj; simp
              · have hne : (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (m + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                  intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
                simp [hj, hne])]
          exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ v
  exact hsingle i _

/-- **Pairwise-Independent Chebyshev Tail Bound**:
    For pairwise uncorrelated centered variables `X_1, ..., X_n` with `X_i(ω)² ≤ 1`,
    the count of bad outcomes with `|∑_i X_i(ω)| ≥ t` satisfies
    `badCount · t² ≤ N · n`. -/
theorem pairwise_chebyshev_tail {n N : Nat} (X : Fin n → Fin N → Int)
    (hPair : PairwiseUncorrelated X)
    (hUnit : ∀ i ω, X i ω * X i ω ≤ 1) (t : Int) :
    finSum (fun ω => if t * t ≤ finSum (fun i => X i ω) * finSum (fun i => X i ω)
                     then t * t else 0) ≤ (N : Int) * (n : Int) := by
  have hmarkov := even_moment_markov_tail (fun ω => finSum (fun i => X i ω)) 1 t
  have hpow2 : ∀ a : Int, intPow a (2 * 1) = a * a := by
    intro a; simp [intPow]
  simp only [hpow2] at hmarkov
  rw [pairwise_variance_additive X hPair] at hmarkov
  have hbound : finSum (fun i : Fin n => finSum (fun ω : Fin N => X i ω * X i ω)) ≤
      (N : Int) * (n : Int) := by
    have h1 : finSum (fun i : Fin n => finSum (fun ω : Fin N => X i ω * X i ω)) ≤
        finSum (fun _ : Fin n => (N : Int)) := by
      apply finSum_le; intro i
      have h2 := finSum_le (fun ω : Fin N => X i ω * X i ω) (fun _ => 1) (fun ω => hUnit i ω)
      rw [finSum_const, Int.mul_one] at h2
      exact h2
    rw [finSum_const, Int.mul_comm] at h1
    exact h1
  exact Int.le_trans hmarkov hbound

/-! ### Part 3: 4-Wise Independent Fourth-Moment Bound & Quartic Tail -/

/-- `4`-wise centered Rademacher property: `X_i(ω)² = 1` and every 4-tuple `(i, j, k, l)`
    in which some index appears an odd number of times has zero expectation:
    equivalently, `∑_ω X_i X_j X_k X_l = N` if indices pair up (`i=j ∧ k=l`, or `i=k ∧ j=l`,
    or `i=l ∧ j=k`), and `0` otherwise. -/
def FourWiseRademacher {n N : Nat} (X : Fin n → Fin N → Int) : Prop :=
  ∀ i j k l : Fin n,
    finSum (fun ω => X i ω * X j ω * X k ω * X l ω) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (N : Int) else 0

/-- **4-Wise Independent Fourth-Moment Bound**:
    For any `4`-wise independent Rademacher family `X : Fin n → Fin N → Int`,
    `∑_ω (∑_i X_i(ω))⁴ ≤ 3 · N · n²`. -/
theorem fourwise_fourth_moment_bound {n N : Nat} (X : Fin n → Fin N → Int)
    (h4 : FourWiseRademacher X) :
    finSum (fun ω => intPow (finSum (fun i => X i ω)) (2 * 2)) ≤
    3 * (N : Int) * ((n : Int) * (n : Int)) := by
  have hpow4 : ∀ a : Int, intPow a (2 * 2) = a * a * a * a := by
    intro a; simp [intPow, Int.mul_assoc]
  simp only [hpow4]
  have hexpand : ∀ ω : Fin N,
      finSum (fun i => X i ω) * finSum (fun i => X i ω) *
      finSum (fun i => X i ω) * finSum (fun i => X i ω) =
      finSum (fun i => finSum (fun j => finSum (fun k => finSum (fun l =>
        X i ω * X j ω * X k ω * X l ω)))) := by
    intro ω
    let S := finSum (fun i => X i ω)
    have h1 : S * S * S * S = finSum (fun i => X i ω * (S * S * S)) := by
      rw [finSum_mul_const (fun i => X i ω) (S * S * S)]
      simp only [S, Int.mul_assoc]
    have h2 : ∀ i, X i ω * (S * S * S) = finSum (fun j => X i ω * X j ω * (S * S)) := by
      intro i
      have : finSum (fun j => X i ω * X j ω * (S * S)) =
          X i ω * (finSum (fun j => X j ω) * (S * S)) := by
        rw [finSum_mul_const (fun j => X i ω * X j ω) (S * S), finSum_const_mul (X i ω), Int.mul_assoc]
      rw [this]; simp only [S, Int.mul_assoc]
    have h3 : ∀ i j, X i ω * X j ω * (S * S) =
        finSum (fun k => X i ω * X j ω * X k ω * S) := by
      intro i j
      have : finSum (fun k => X i ω * X j ω * X k ω * S) =
          (X i ω * X j ω) * (finSum (fun k => X k ω) * S) := by
        rw [finSum_mul_const (fun k => X i ω * X j ω * X k ω) S, finSum_const_mul (X i ω * X j ω), Int.mul_assoc]
      rw [this]
    have h4' : ∀ i j k, X i ω * X j ω * X k ω * S =
        finSum (fun l => X i ω * X j ω * X k ω * X l ω) := by
      intro i j k
      rw [← finSum_const_mul]
    calc S * S * S * S
        = finSum (fun i => X i ω * (S * S * S)) := h1
      _ = finSum (fun i => finSum (fun j => X i ω * X j ω * (S * S))) := by
          apply finSum_congr; intro i; exact h2 i
      _ = finSum (fun i => finSum (fun j => finSum (fun k => X i ω * X j ω * X k ω * S))) := by
          apply finSum_congr; intro i; apply finSum_congr; intro j; exact h3 i j
      _ = finSum (fun i => finSum (fun j => finSum (fun k => finSum (fun l => X i ω * X j ω * X k ω * X l ω)))) := by
          apply finSum_congr; intro i; apply finSum_congr; intro j; apply finSum_congr; intro k; exact h4' i j k
  rw [finSum_congr _ _ hexpand]
  -- Push `finSum` over `ω` inside the 4 sums
  rw [finSum_swap]
  have hpush1 : ∀ i : Fin n,
      finSum (fun ω => finSum (fun j => finSum (fun k => finSum (fun l => X i ω * X j ω * X k ω * X l ω)))) =
      finSum (fun j => finSum (fun k => finSum (fun l => finSum (fun ω => X i ω * X j ω * X k ω * X l ω)))) := by
    intro i
    rw [finSum_swap]
    apply finSum_congr; intro j
    rw [finSum_swap]
    apply finSum_congr; intro k
    rw [finSum_swap]
  rw [finSum_congr _ _ hpush1]
  have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hsingle : ∀ {m : Nat} (idx : Fin m) (v : Int),
      finSum (fun j : Fin m => if j = idx then v else 0) = v := by
    intro m
    induction m with
    | zero => intro idx; exact Fin.elim0 idx
    | succ m ih =>
      intro idx v
      cases idx with
      | mk iv hiv =>
        cases iv with
        | zero =>
          simp only [finSum, ↓reduceIte]
          have hz : finSum (fun j : Fin m =>
              if (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩
              then v else 0) = 0 := by
            rw [finSum_congr _ (fun _ => 0) (fun j => by simp)]; exact finSum_zero
          rw [hz]; omega
        | succ iv' =>
          simp only [finSum]
          have hne0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
            intro e; have := congrArg Fin.val e; simp at this
          simp only [hne0, ↓reduceIte, Int.zero_add]
          rw [finSum_congr _ (fun j : Fin m => if j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ then v else 0)
            (fun j => by
              by_cases hj : j = ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
              · subst hj; simp
              · have hne : (⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩ : Fin (m + 1)) ≠ ⟨iv' + 1, hiv⟩ := by
                  intro e; apply hj; exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
                simp [hj, hne])]
          exact ih ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ v
  have hstep :
      finSum (fun i => finSum (fun j => finSum (fun k => finSum (fun l =>
        finSum (fun ω => X i ω * X j ω * X k ω * X l ω))))) ≤
      finSum (fun i : Fin n => finSum (fun j : Fin n => finSum (fun k : Fin n => finSum (fun l : Fin n =>
        (if i = j ∧ k = l then (N : Int) else 0) +
        (if i = k ∧ j = l then (N : Int) else 0) +
        (if i = l ∧ j = k then (N : Int) else 0))))) := by
    apply finSum_le; intro i; apply finSum_le; intro j; apply finSum_le; intro k; apply finSum_le; intro l
    rw [h4 i j k l]
    by_cases p1 : i = j ∧ k = l <;> by_cases p2 : i = k ∧ j = l <;> by_cases p3 : i = l ∧ j = k <;>
      simp [p1, p2, p3] <;> omega
  have hsum1 : finSum (fun i : Fin n => finSum (fun j : Fin n => finSum (fun k : Fin n => finSum (fun l : Fin n =>
      if i = j ∧ k = l then (N : Int) else 0)))) = (N : Int) * ((n : Int) * (n : Int)) := by
    have hinner : ∀ i j k : Fin n,
        finSum (fun l : Fin n => if i = j ∧ k = l then (N : Int) else 0) =
        if i = j then (N : Int) else 0 := by
      intro i j k
      by_cases hij : i = j
      · simp only [hij, true_and, ↓reduceIte]
        rw [finSum_congr _ (fun l => if l = k then (N : Int) else 0) (fun l => by
          by_cases h : l = k
          · subst h; simp
          · have h' : k ≠ l := fun e => h e.symm; simp [h, h'])]
        exact hsingle k (N : Int)
      · simp only [hij, false_and, ↓reduceIte]; exact finSum_zero
    have hinner2 : ∀ i j : Fin n,
        finSum (fun _ : Fin n => if i = j then (N : Int) else 0) =
        if j = i then (n : Int) * (N : Int) else 0 := by
      intro i j; rw [finSum_const]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]
    have hinner3 : ∀ i : Fin n,
        finSum (fun j : Fin n => if j = i then (n : Int) * (N : Int) else 0) = (n : Int) * (N : Int) :=
      fun i => hsingle i _
    simp only [hinner, hinner2, hinner3, finSum_const]
    rw [Int.mul_comm (n : Int) (N : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (N : Int), Int.mul_assoc]
  have hsum2 : finSum (fun i : Fin n => finSum (fun j : Fin n => finSum (fun k : Fin n => finSum (fun l : Fin n =>
      if i = k ∧ j = l then (N : Int) else 0)))) = (N : Int) * ((n : Int) * (n : Int)) := by
    have hinner : ∀ i j k : Fin n,
        finSum (fun l : Fin n => if i = k ∧ j = l then (N : Int) else 0) =
        if k = i then (N : Int) else 0 := by
      intro i j k
      by_cases hki : k = i
      · subst hki; simp only [true_and, ↓reduceIte]
        rw [finSum_congr _ (fun l => if l = j then (N : Int) else 0) (fun l => by
          by_cases h : l = j
          · subst h; simp
          · have h' : j ≠ l := fun e => h e.symm; simp [h, h'])]
        exact hsingle j (N : Int)
      · have hik : i ≠ k := fun h => hki h.symm
        simp only [hik, hki, false_and, ↓reduceIte]; exact finSum_zero
    have hinner2 : ∀ i : Fin n,
        finSum (fun k : Fin n => if k = i then (N : Int) else 0) = (N : Int) :=
      fun i => hsingle i (N : Int)
    simp only [hinner, hinner2, finSum_const]
    rw [Int.mul_comm (n : Int) (N : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (N : Int), Int.mul_assoc]
  have hsum3 : finSum (fun i : Fin n => finSum (fun j : Fin n => finSum (fun k : Fin n => finSum (fun l : Fin n =>
      if i = l ∧ j = k then (N : Int) else 0)))) = (N : Int) * ((n : Int) * (n : Int)) := by
    have hinner : ∀ i j k : Fin n,
        finSum (fun l : Fin n => if i = l ∧ j = k then (N : Int) else 0) =
        if k = j then (N : Int) else 0 := by
      intro i j k
      by_cases hkj : k = j
      · subst hkj; simp only [and_true, ↓reduceIte]
        rw [finSum_congr _ (fun l => if l = i then (N : Int) else 0) (fun l => by
          by_cases h : l = i
          · subst h; simp
          · have h' : i ≠ l := fun e => h e.symm; simp [h, h'])]
        exact hsingle i (N : Int)
      · have hjk : j ≠ k := fun h => hkj h.symm
        simp only [hjk, hkj, and_false, ↓reduceIte]; exact finSum_zero
    have hinner2 : ∀ j : Fin n,
        finSum (fun k : Fin n => if k = j then (N : Int) else 0) = (N : Int) :=
      fun j => hsingle j (N : Int)
    simp only [hinner, hinner2, finSum_const]
    rw [Int.mul_comm (n : Int) (N : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (N : Int), Int.mul_assoc]
  simp only [finSum_add] at hstep
  rw [hsum1, hsum2, hsum3] at hstep
  have h3 : (N : Int) * ((n : Int) * (n : Int)) + (N : Int) * ((n : Int) * (n : Int)) +
            (N : Int) * ((n : Int) * (n : Int)) = 3 * (N : Int) * ((n : Int) * (n : Int)) := by
    rw [Int.mul_assoc 3 (N : Int)]; omega
  omega

/-- **4-Wise Independent Quartic Tail Bound (`O(n² / t⁴)`)**:
    For any `4`-wise independent Rademacher family `X : Fin n → Fin N → Int` and threshold `t`,
    `badCount · t⁴ ≤ 3 · N · n²`. -/
theorem fourwise_quartic_tail {n N : Nat} (X : Fin n → Fin N → Int)
    (h4 : FourWiseRademacher X) (t : Int) :
    finSum (fun ω => if t * t ≤ finSum (fun i => X i ω) * finSum (fun i => X i ω)
                     then intPow t (2 * 2) else 0) ≤
    3 * (N : Int) * ((n : Int) * (n : Int)) :=
  Int.le_trans (even_moment_markov_tail (fun ω => finSum (fun i => X i ω)) 2 t)
               (fourwise_fourth_moment_bound X h4)

#print axioms even_moment_markov_tail
#print axioms pairwise_variance_additive
#print axioms pairwise_chebyshev_tail
#print axioms fourwise_fourth_moment_bound
#print axioms fourwise_quartic_tail

end ComplexityTheory.KWiseTailBounds
