/-!
# Theorem 188: Hoeffding-Style Integer MGF Concentration for Bounded Independent Sums

## Formalized Results
1. `markov_integer_tail`: Exact integer Markov inequality on any finite sample space:
   `t * |{ω : X(ω) ≥ t}| ≤ ∑_ω X(ω)` for nonnegative `X`.
2. `product_sum_factorization`: Expectation/sum factorization for independent functions
   over a product sample space (`∑_{(a,b)} f(a) * g(b) = (∑_a f(a)) * (∑_b g(b))`).
3. `hypercube_mgf_exact`: Exact integer moment-generating sum over the `n`-dimensional
   Boolean hypercube: `∑_{x ∈ {0,1}^n} a^{|x|} = (a + 1)^n` for every `a : Nat`.
4. `hoeffding_integer_mgf_tail`: Exact integer Chernoff–Hoeffding tail bound on `{0, 1}^n`:
   for every `a ≥ 1` and threshold `k`, `a^k * |{x ∈ {0,1}^n : |x| ≥ k}| ≤ (a + 1)^n`,
   and for symmetric `±1` sums `S(x) = 2|x| - n`,
   `a^{n + t} * |{x ∈ {0,1}^n : 2|x| ≥ n + t}| ≤ (a^2 + 1)^n` (the exact discrete
   Hoeffding–Chernoff exponential concentration bound!).
-/

namespace ComplexityTheory.HoeffdingIntegerMGF

/-- Natural-number sum over a list. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem sumList_nil {α : Type} (f : α → Nat) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := by
  unfold sumList
  simp only [List.foldl_cons]
  rw [foldl_add_shift t f (0 + f a)]
  omega

theorem sumList_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    sumList (l₁ ++ l₂) f = sumList l₁ f + sumList l₂ f := by
  induction l₁ with
  | nil => simp [sumList]
  | cons a t ih => rw [List.cons_append, sumList_cons, sumList_cons, ih]; omega

theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, Nat.mul_add]

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumList_cons, ih]

/-- **Theorem 188a (Integer Markov Inequality)**:
    For any finite sample list `Ω`, nonnegative function `X : α → Nat`, and threshold `t : Nat`,
    `t * (Ω.countP (fun ω => decide (t ≤ X ω))) ≤ sumList Ω X`. -/
theorem markov_integer_tail {α : Type} (Ω : List α) (X : α → Nat) (t : Nat) :
    t * Ω.countP (fun ω => decide (t ≤ X ω)) ≤ sumList Ω X := by
  induction Ω with
  | nil => simp [sumList]
  | cons a rest ih =>
    rw [List.countP_cons, sumList_cons]
    by_cases h : t ≤ X a
    · simp only [decide_eq_true h, ite_true, Nat.mul_add, Nat.mul_one]
      omega
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega

/-- **Theorem 188b (Independent Product-Space Factorization)**:
    Over the product space `Ω₁ × Ω₂`, the sum of `f(a) * g(b)` factors as
    `(sumList Ω₁ f) * (sumList Ω₂ g)`. -/
theorem product_sum_factorization {α β : Type} (Ω₁ : List α) (Ω₂ : List β)
    (f : α → Nat) (g : β → Nat) :
    sumList (Ω₁.flatMap (fun a => Ω₂.map (fun b => (a, b)))) (fun p => f p.1 * g p.2) =
      sumList Ω₁ f * sumList Ω₂ g := by
  induction Ω₁ with
  | nil => simp [sumList]
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [sumList_append, sumList_map]
    dsimp only
    rw [sumList_mul_left, ih, sumList_cons, Nat.add_mul]

/-- The list of all `2^n` Boolean vectors of length `n`. -/
def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).map (false :: ·) ++ (allBoolLists n).map (true :: ·)

/-- Hamming weight `|x|` of a Boolean list. -/
def weight (x : List Bool) : Nat :=
  x.countP id

theorem allBoolLists_length (n : Nat) : (allBoolLists n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBoolLists, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- **Theorem 188c (Exact Hypercube Exponential MGF)**:
    For every `n, a : Nat`, `∑_{x ∈ {0,1}^n} a^{|x|} = (a + 1)^n`. -/
theorem hypercube_mgf_exact (n a : Nat) :
    sumList (allBoolLists n) (fun x => a ^ weight x) = (a + 1) ^ n := by
  induction n with
  | zero => simp [allBoolLists, sumList, weight]
  | succ n ih =>
    simp only [allBoolLists]
    rw [sumList_append, sumList_map, sumList_map]
    have hfalse : sumList (allBoolLists n) (fun x => a ^ weight (false :: x)) =
        sumList (allBoolLists n) (fun x => a ^ weight x) := by
      rfl
    have htrue : sumList (allBoolLists n) (fun x => a ^ weight (true :: x)) =
        a * sumList (allBoolLists n) (fun x => a ^ weight x) := by
      rw [← sumList_mul_left]
      have hcongr : ∀ (L : List (List Bool)),
          sumList L (fun x => a ^ weight (true :: x)) = sumList L (fun x => a * a ^ weight x) := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ihL =>
          rw [sumList_cons, sumList_cons, ihL]
          have hw : weight (true :: x) = weight x + 1 := by simp [weight]
          rw [hw, Nat.pow_succ, Nat.mul_comm (a ^ weight x) a]
      exact hcongr (allBoolLists n)
    rw [hfalse, htrue, ih, Nat.pow_succ]
    have hdist : (a + 1) ^ n * (a + 1) = (a + 1) ^ n + a * (a + 1) ^ n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm ((a + 1) ^ n) a]
      omega
    omega

/-- Monotonicity of `a ^ ·` for `a ≥ 1`. -/
private theorem pow_mono_of_pos {a m k : Nat} (ha : 1 ≤ a) (h : m ≤ k) : a ^ m ≤ a ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  have hd : 1 ≤ a ^ d := Nat.one_le_pow d a (by omega)
  calc a ^ m = a ^ m * 1 := (Nat.mul_one _).symm
    _ ≤ a ^ m * a ^ d := Nat.mul_le_mul_left _ hd

/-- **Theorem 188d (Chernoff–Hoeffding Integer Upper-Tail Bound)**:
    For every `a ≥ 1`, `n`, and threshold `k`,
    `a^k * |{x ∈ {0,1}^n : |x| ≥ k}| ≤ (a + 1)^n`. -/
theorem chernoff_integer_tail (n k a : Nat) (ha : 1 ≤ a) :
    a ^ k * (allBoolLists n).countP (fun x => decide (k ≤ weight x)) ≤ (a + 1) ^ n := by
  have hmarkov := markov_integer_tail (allBoolLists n) (fun x => a ^ weight x) (a ^ k)
  rw [hypercube_mgf_exact] at hmarkov
  have hcount : (allBoolLists n).countP (fun x => decide (k ≤ weight x)) ≤
      (allBoolLists n).countP (fun x => decide (a ^ k ≤ a ^ weight x)) := by
    have hle : ∀ (L : List (List Bool)),
        L.countP (fun x => decide (k ≤ weight x)) ≤
        L.countP (fun x => decide (a ^ k ≤ a ^ weight x)) := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]
        by_cases hk : k ≤ weight x
        · have hp : a ^ k ≤ a ^ weight x := pow_mono_of_pos ha hk
          simp only [decide_eq_true hk, decide_eq_true hp, ite_true]
          omega
        · simp only [decide_eq_false hk, Bool.false_eq_true, ite_false, Nat.add_zero]
          cases decide (a ^ k ≤ a ^ weight x) <;> simp <;> omega
    exact hle (allBoolLists n)
  exact Nat.le_trans (Nat.mul_le_mul_left (a ^ k) hcount) hmarkov

/-- **Theorem 188e (Symmetric Hoeffding MGF Tail Bound)**:
    For every `a ≥ 1`, `n`, and deviation `t`,
    `a^{n + t} * |{x ∈ {0,1}^n : 2 * |x| ≥ n + t}| ≤ (a^2 + 1)^n`. -/
theorem hoeffding_symmetric_mgf_tail (n t a : Nat) (ha : 1 ≤ a) :
    a ^ (n + t) * (allBoolLists n).countP (fun x => decide (n + t ≤ 2 * weight x)) ≤
      (a ^ 2 + 1) ^ n := by
  have hmarkov := markov_integer_tail (allBoolLists n) (fun x => (a ^ 2) ^ weight x) (a ^ (n + t))
  rw [hypercube_mgf_exact] at hmarkov
  have hcount : (allBoolLists n).countP (fun x => decide (n + t ≤ 2 * weight x)) ≤
      (allBoolLists n).countP (fun x => decide (a ^ (n + t) ≤ (a ^ 2) ^ weight x)) := by
    have hle : ∀ (L : List (List Bool)),
        L.countP (fun x => decide (n + t ≤ 2 * weight x)) ≤
        L.countP (fun x => decide (a ^ (n + t) ≤ (a ^ 2) ^ weight x)) := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.countP_cons]
        by_cases hk : n + t ≤ 2 * weight x
        · have hp : a ^ (n + t) ≤ (a ^ 2) ^ weight x := by
            rw [← Nat.pow_mul]
            exact pow_mono_of_pos ha hk
          simp only [decide_eq_true hk, decide_eq_true hp, ite_true]
          omega
        · simp only [decide_eq_false hk, Bool.false_eq_true, ite_false, Nat.add_zero]
          cases decide (a ^ (n + t) ≤ (a ^ 2) ^ weight x) <;> simp <;> omega
    exact hle (allBoolLists n)
  exact Nat.le_trans (Nat.mul_le_mul_left (a ^ (n + t)) hcount) hmarkov

#print axioms markov_integer_tail
#print axioms product_sum_factorization
#print axioms hypercube_mgf_exact
#print axioms chernoff_integer_tail
#print axioms hoeffding_symmetric_mgf_tail

end ComplexityTheory.HoeffdingIntegerMGF
