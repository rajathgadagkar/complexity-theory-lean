/-
  Theorem 119: The Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Impagliazzo, Levin, and Luby (1989) proved that any 2-universal hash family
  `H : X → Fin M` is a strong randomness extractor: if a source `X` has low
  collision probability `CP(X) = ∑_x P(x)^2 ≤ 2^{-k}`, then the joint
  distribution `(H, H(X))` is close to uniform `(H, U_M)` in L₂ and L₁ distance.

  We formalize the exact cleared-denominator integer core:
    1. `Universal2 H`: A nonempty finite family `H` of hash functions `Fin N → Fin M`
       is 2-universal if for all distinct `x ≠ y ∈ Fin N`,
         `M · |{h ∈ H : h x = h y}| ≤ |H|`.
    2. `lhl_collision_bound` (Exact LHL Collision Probability Inequality):
       For any weight vector `w : Fin N → Int` (with `w x ≥ 0`, total weight
       `W = ∑_x w x`, and collision sum `CP = ∑_x w x^2`), the sum of squared
       bucket weights `B(h, y) = ∑_{x : h x = y} w x` over all `h ∈ H, y ∈ Fin M`
       satisfies:
         `M · ∑_{h ∈ H} ∑_{y ∈ Fin M} B(h, y)^2 ≤ |H| · (M · CP + W^2)`.
    3. `lhl_l2_uniformity_bound` (Exact LHL L₂ Distance from Uniformity):
       Subtracting the uniform expectation `W / M` (cleared by `M`), the total
       squared deviation of `(H, H(X))` from uniform satisfies:
         `∑_{h ∈ H} ∑_{y ∈ Fin M} (M · B(h, y) - W)^2 ≤ |H| · M^2 · CP`.
       Dividing by `|H| · M^2 · W^2` gives the classical Leftover Hash Lemma
       L₂ bound `E_h[‖h(X) - U_M‖₂²] ≤ CP(X)`, and by Cauchy–Schwarz the
       statistical distance `Δ((H, H(X)), (H, U_M)) ≤ ½ √(M · CP(X))`!
-/

namespace ComplexityTheory.LeftoverHashLemma

/-- Integer sum over a list. -/
def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

private theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.mul_add]

private theorem sumL_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.add_mul]

private theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL]
  | cons _ t ih =>
    simp only [sumL, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem sumL_zero {α : Type} (l : List α) : sumL l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [sumL, ih]

private theorem sumL_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumL l1 (fun a => sumL l2 (fun b => f a b)) =
    sumL l2 (fun b => sumL l1 (fun a => f a b)) := by
  induction l1 with
  | nil => simp [sumL, sumL_zero]
  | cons a t ih => simp only [sumL, sumL_add, ih]

private theorem sumL_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumL]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumL_le {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumL]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- A 2-universal hash family `H` of functions `Fin N → Fin M`. -/
structure Universal2 (N M : Nat) where
  hashes : List (Fin N → Fin M)
  univ2 : ∀ x y : Fin N, x ≠ y →
    (M : Int) * ((hashes.filter (fun h => h x == h y)).length : Int) ≤ (hashes.length : Int)

/-- Bucket weight `B(h, y) = ∑_{x : h x = y} w x`. -/
def bucketWeight {N M : Nat} (w : Fin N → Int) (h : Fin N → Fin M) (y : Fin M) : Int :=
  sumL (List.finRange N) (fun x => if h x == y then w x else 0)

/-- Delta collapse over `List.finRange M`. -/
private theorem sumL_finRange_delta {M : Nat} (y0 : Fin M) (c : Int) :
    sumL (List.finRange M) (fun y => if y0 == y then c else 0) = c := by
  have aux : ∀ (l : List (Fin M)), l.Nodup →
      sumL l (fun y => if y0 == y then c else 0) = if y0 ∈ l then c else 0 := by
    intro l
    induction l with
    | nil => intro _; simp [sumL]
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [sumL, ih hnd.2, List.mem_cons]
      by_cases hay : y0 = a
      · subst hay
        have hnot : y0 ∉ t := hnd.1
        simp [hnot]
      · have hbeq : (y0 == a) = false := beq_false_of_ne hay
        simp [hbeq, hay]
  have h1 := aux (List.finRange M) (List.nodup_finRange M)
  simpa [List.mem_finRange] using h1

/-- Summing `bucketWeight w h y` over all `y ∈ Fin M` recovers total weight `W = ∑_x w x`. -/
theorem sum_bucketWeight {N M : Nat} (w : Fin N → Int) (h : Fin N → Fin M) :
    sumL (List.finRange M) (fun y => bucketWeight w h y) =
    sumL (List.finRange N) w := by
  unfold bucketWeight
  rw [sumL_swap]
  apply sumL_congr; intro x _
  exact sumL_finRange_delta (h x) (w x)

/-- Summing `bucketWeight(h, y)^2` over `y ∈ Fin M` equals the collision sum
    `∑_{x1, x2} w(x1) w(x2) · 1[h(x1) = h(x2)]`. -/
theorem sum_bucketWeight_sq {N M : Nat} (w : Fin N → Int) (h : Fin N → Fin M) :
    sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y) =
    sumL (List.finRange N) (fun x1 => sumL (List.finRange N) (fun x2 =>
      if h x1 == h x2 then w x1 * w x2 else 0)) := by
  have h1 : sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y) =
      sumL (List.finRange M) (fun y =>
        sumL (List.finRange N) (fun x1 =>
          sumL (List.finRange N) (fun x2 =>
            (if h x1 == y then w x1 else 0) * (if h x2 == y then w x2 else 0)))) := by
    apply sumL_congr; intro y _
    unfold bucketWeight
    rw [← sumL_mul_right]
    apply sumL_congr; intro x1 _
    rw [← sumL_mul_left]
  rw [h1, sumL_swap]
  apply sumL_congr; intro x1 _
  rw [sumL_swap]
  apply sumL_congr; intro x2 _
  have hmatch : sumL (List.finRange M) (fun y =>
      (if h x1 == y then w x1 else 0) * (if h x2 == y then w x2 else 0)) =
      sumL (List.finRange M) (fun y =>
      if h x1 == y then (if h x1 == h x2 then w x1 * w x2 else 0) else 0) := by
    apply sumL_congr; intro y _
    by_cases h1y : h x1 = y
    · subst h1y
      by_cases h2y : h x2 = h x1
      · simp [h2y]
      · have hb1 : (h x2 == h x1) = false := beq_false_of_ne h2y
        have hb2 : (h x1 == h x2) = false := beq_false_of_ne (fun h => h2y h.symm)
        simp [hb1, hb2]
    · simp [beq_false_of_ne h1y]
  rw [hmatch, sumL_finRange_delta (h x1)]

/-- Filter count as `sumL` of 0/1 indicators. -/
private theorem sumL_filter_eq {α : Type} (l : List α) (p : α → Bool) (c : Int) :
    sumL l (fun x => if p x then c else 0) = ((l.filter p).length : Int) * c := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih =>
    simp only [sumL, List.filter_cons, ih]
    cases p a with
    | true =>
      simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega
    | false => simp

/-- Theorem 1 (Leftover Hash Lemma — Collision Probability Inequality):
    For any 2-universal family `H : Universal2 N M` and nonnegative weights `w : Fin N → Int`,
      `M · ∑_{h ∈ H} ∑_{y ∈ Fin M} B(h, y)^2 ≤ |H| · (M · CP + W^2)`,
    where `W = ∑_x w x` and `CP = ∑_x w x^2`. -/
theorem lhl_collision_bound {N M : Nat} (H : Universal2 N M) (w : Fin N → Int)
    (hnonneg : ∀ x, 0 ≤ w x) :
    let W := sumL (List.finRange N) w
    let CP := sumL (List.finRange N) (fun x => w x * w x)
    (M : Int) * sumL H.hashes (fun h =>
      sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y)) ≤
    (H.hashes.length : Int) * ((M : Int) * CP + W * W) := by
  intro W CP
  -- Rewrite LHS via `sum_bucketWeight_sq` and swap `h` inside `(x1, x2)`.
  have h1 : sumL H.hashes (fun h =>
      sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y)) =
      sumL (List.finRange N) (fun x1 => sumL (List.finRange N) (fun x2 =>
        ((H.hashes.filter (fun h => h x1 == h x2)).length : Int) * (w x1 * w x2))) := by
    have ha : sumL H.hashes (fun h =>
        sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y)) =
        sumL H.hashes (fun h => sumL (List.finRange N) (fun x1 => sumL (List.finRange N) (fun x2 =>
          if h x1 == h x2 then w x1 * w x2 else 0))) :=
      sumL_congr _ (fun h _ => sum_bucketWeight_sq w h)
    rw [ha, sumL_swap]
    apply sumL_congr; intro x1 _
    rw [sumL_swap]
    apply sumL_congr; intro x2 _
    exact sumL_filter_eq H.hashes (fun h => h x1 == h x2) (w x1 * w x2)
  rw [h1, ← sumL_mul_left]
  -- Bound each `(x1, x2)` term:
  --   if `x1 = x2`: `M * |H| * w(x1)^2`
  --   if `x1 ≠ x2`: `M * |{h : h x1 = h x2}| * w(x1) w(x2) ≤ |H| * w(x1) w(x2)`.
  have hbound : sumL (List.finRange N) (fun x1 =>
      (M : Int) * sumL (List.finRange N) (fun x2 =>
        ((H.hashes.filter (fun h => h x1 == h x2)).length : Int) * (w x1 * w x2))) ≤
      sumL (List.finRange N) (fun x1 =>
        sumL (List.finRange N) (fun x2 =>
          (if x1 == x2 then (M : Int) * (H.hashes.length : Int) else (H.hashes.length : Int)) *
          (w x1 * w x2))) := by
    apply sumL_le; intro x1 _
    rw [← sumL_mul_left]
    apply sumL_le; intro x2 _
    have hw_nn : 0 ≤ w x1 * w x2 := Int.mul_nonneg (hnonneg x1) (hnonneg x2)
    by_cases heq : x1 = x2
    · subst heq
      have hfilt : H.hashes.filter (fun h => h x1 == h x1) = H.hashes := by
        simp [List.filter_eq_self]
      rw [hfilt]
      simp only [beq_self_eq_true, ↓reduceIte, Int.mul_assoc]
      exact Int.le_refl _
    · have hbeq : (x1 == x2) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hu := H.univ2 x1 x2 heq
      rw [← Int.mul_assoc]
      exact Int.mul_le_mul_of_nonneg_right hu hw_nn
  -- Upper bound `≤ |H| * (M * CP + W * W)` since `x1 = x2` has `M * |H| ≤ M * |H| + |H|`.
  have htop : sumL (List.finRange N) (fun x1 =>
      sumL (List.finRange N) (fun x2 =>
        (if x1 == x2 then (M : Int) * (H.hashes.length : Int) else (H.hashes.length : Int)) *
        (w x1 * w x2))) ≤
      (H.hashes.length : Int) * ((M : Int) * CP + W * W) := by
    have hsplit : sumL (List.finRange N) (fun x1 =>
        sumL (List.finRange N) (fun x2 =>
          (if x1 == x2 then (M : Int) * (H.hashes.length : Int) else (H.hashes.length : Int)) *
          (w x1 * w x2))) ≤
        sumL (List.finRange N) (fun x1 =>
          sumL (List.finRange N) (fun x2 =>
            (if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0) +
            (H.hashes.length : Int) * (w x1 * w x2))) := by
      apply sumL_le; intro x1 _
      apply sumL_le; intro x2 _
      have hw_nn : 0 ≤ (H.hashes.length : Int) * (w x1 * w x2) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg (hnonneg x1) (hnonneg x2))
      cases (x1 == x2) <;> simp <;> omega
    have hrhs : sumL (List.finRange N) (fun x1 =>
        sumL (List.finRange N) (fun x2 =>
          (if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0) +
          (H.hashes.length : Int) * (w x1 * w x2))) =
        (H.hashes.length : Int) * ((M : Int) * CP + W * W) := by
      have hadd : sumL (List.finRange N) (fun x1 =>
          sumL (List.finRange N) (fun x2 =>
            (if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0) +
            (H.hashes.length : Int) * (w x1 * w x2))) =
          sumL (List.finRange N) (fun x1 =>
            sumL (List.finRange N) (fun x2 =>
              if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0)) +
          sumL (List.finRange N) (fun x1 =>
            sumL (List.finRange N) (fun x2 => (H.hashes.length : Int) * (w x1 * w x2))) := by
        rw [← sumL_add]
        apply sumL_congr; intro x1 _
        exact sumL_add _ _ _
      rw [hadd]
      have hdiag : sumL (List.finRange N) (fun x1 =>
          sumL (List.finRange N) (fun x2 =>
            if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0)) =
          (H.hashes.length : Int) * ((M : Int) * CP) := by
        have hd1 : sumL (List.finRange N) (fun x1 =>
            sumL (List.finRange N) (fun x2 =>
              if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0)) =
            sumL (List.finRange N) (fun x1 =>
              (M : Int) * (H.hashes.length : Int) * (w x1 * w x1)) := by
          apply sumL_congr; intro x1 _
          have hcongr : sumL (List.finRange N) (fun x2 =>
              if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x2) else 0) =
              sumL (List.finRange N) (fun x2 =>
              if x1 == x2 then (M : Int) * (H.hashes.length : Int) * (w x1 * w x1) else 0) := by
            apply sumL_congr; intro x2 _
            by_cases h : x1 = x2
            · subst h; simp
            · simp [beq_false_of_ne h]
          rw [hcongr, sumL_finRange_delta x1]
        rw [hd1, sumL_mul_left]
        ac_rfl
      have hoff : sumL (List.finRange N) (fun x1 =>
          sumL (List.finRange N) (fun x2 => (H.hashes.length : Int) * (w x1 * w x2))) =
          (H.hashes.length : Int) * (W * W) := by
        have h2 : sumL (List.finRange N) (fun x1 =>
            sumL (List.finRange N) (fun x2 => (H.hashes.length : Int) * (w x1 * w x2))) =
            (H.hashes.length : Int) * sumL (List.finRange N) (fun x1 =>
              w x1 * sumL (List.finRange N) w) := by
          rw [← sumL_mul_left]
          apply sumL_congr; intro x1 _
          rw [← sumL_mul_left, ← sumL_mul_left]
        rw [h2, sumL_mul_right]
      rw [hdiag, hoff, Int.mul_add]
    exact hrhs ▸ hsplit
  exact Int.le_trans hbound htop

/-- Theorem 2 (Leftover Hash Lemma — L₂ Distance from Uniformity, ILL 1989):
    For any 2-universal family `H : Universal2 N M` and nonnegative source weights `w`:
      `∑_{h ∈ H} ∑_{y ∈ Fin M} (M · B(h, y) - W)^2 ≤ |H| · M^2 · CP`. -/
theorem lhl_l2_uniformity_bound {N M : Nat} (H : Universal2 N M) (w : Fin N → Int)
    (hnonneg : ∀ x, 0 ≤ w x) :
    let W := sumL (List.finRange N) w
    let CP := sumL (List.finRange N) (fun x => w x * w x)
    sumL H.hashes (fun h =>
      sumL (List.finRange M) (fun y =>
        ((M : Int) * bucketWeight w h y - W) * ((M : Int) * bucketWeight w h y - W))) ≤
    (H.hashes.length : Int) * ((M : Int) * (M : Int)) * CP := by
  intro W CP
  -- Expand `(M * B - W)^2 = M^2 * B^2 - 2 * M * W * B + W^2` and sum over `y ∈ Fin M`.
  have hexpand : ∀ h : Fin N → Fin M,
      sumL (List.finRange M) (fun y =>
        ((M : Int) * bucketWeight w h y - W) * ((M : Int) * bucketWeight w h y - W)) =
      (M : Int) * ((M : Int) * sumL (List.finRange M) (fun y => bucketWeight w h y * bucketWeight w h y)) -
      (M : Int) * (W * W) := by
    intro h
    have hterm : ∀ y : Fin M,
        ((M : Int) * bucketWeight w h y - W) * ((M : Int) * bucketWeight w h y - W) =
        ((M : Int) * (M : Int)) * (bucketWeight w h y * bucketWeight w h y) -
        (2 * (M : Int) * W) * bucketWeight w h y + W * W := by
      intro y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have ha : (M : Int) * bucketWeight w h y * ((M : Int) * bucketWeight w h y) =
          (M : Int) * (M : Int) * (bucketWeight w h y * bucketWeight w h y) := by ac_rfl
      have hb : (M : Int) * bucketWeight w h y * W = (M : Int) * W * bucketWeight w h y := by ac_rfl
      have hc : W * ((M : Int) * bucketWeight w h y) = (M : Int) * W * bucketWeight w h y := by ac_rfl
      have hd : 2 * (M : Int) * W * bucketWeight w h y =
          (M : Int) * W * bucketWeight w h y + (M : Int) * W * bucketWeight w h y := by
        have h2e : (2 : Int) = 1 + 1 := rfl
        rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul]
      rw [ha, hb, hc, hd]; omega
    rw [sumL_congr _ (fun y _ => hterm y), sumL_add, sumL_sub,
        sumL_mul_left, sumL_mul_left, sumL_const, List.length_finRange, sum_bucketWeight w h]
    have h2 : 2 * (M : Int) * W * W = (M : Int) * (W * W) + (M : Int) * (W * W) := by
      have h2e : (2 : Int) = 1 + 1 := rfl
      rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_assoc]
    rw [h2, Int.mul_assoc]
    omega
  rw [sumL_congr _ (fun h _ => hexpand h), sumL_sub, sumL_mul_left, sumL_mul_left, sumL_const]
  have hcol := lhl_collision_bound H w hnonneg
  have hmul := Int.mul_le_mul_of_nonneg_left hcol (Int.natCast_nonneg M)
  have hrhs : (M : Int) * ((H.hashes.length : Int) * ((M : Int) * CP + W * W)) -
      (H.hashes.length : Int) * ((M : Int) * (W * W)) =
      (H.hashes.length : Int) * ((M : Int) * (M : Int)) * CP := by
    rw [Int.mul_add, Int.mul_add]
    have ha : (M : Int) * ((H.hashes.length : Int) * ((M : Int) * CP)) =
        (H.hashes.length : Int) * ((M : Int) * (M : Int)) * CP := by ac_rfl
    have hb : (M : Int) * ((H.hashes.length : Int) * (W * W)) =
        (H.hashes.length : Int) * ((M : Int) * (W * W)) := by ac_rfl
    rw [ha, hb]; omega
  dsimp only [W, CP] at hrhs ⊢
  omega

end ComplexityTheory.LeftoverHashLemma

#print axioms ComplexityTheory.LeftoverHashLemma.sum_bucketWeight
#print axioms ComplexityTheory.LeftoverHashLemma.sum_bucketWeight_sq
#print axioms ComplexityTheory.LeftoverHashLemma.lhl_collision_bound
#print axioms ComplexityTheory.LeftoverHashLemma.lhl_l2_uniformity_bound
