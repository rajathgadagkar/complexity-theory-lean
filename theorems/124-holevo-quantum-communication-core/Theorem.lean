/-
  Theorem 124: Holevo's Capacity Bound Core — Orthogonal State Packing &
  Unitary Invariance in d-Dimensional Hilbert Space (Holevo 1973)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Alexander Holevo (1973) proved that `n` qubits (a Hilbert space of dimension
  `d = 2^n`) cannot transmit more than `n` classical bits of accessible
  information — in particular, any error-free encoding of `M` classical messages
  into mutually orthogonal quantum states in dimension `d` must satisfy `M ≤ d`
  (so `log₂ M ≤ n` classical bits).

  We formalize the exact finite-dimensional algebraic core over `Int` (for real
  vectors / symmetric matrices, avoiding any floating-point or Mathlib imports):
    1. `inner u v`: Euclidean inner product `∑_{i < d} u i · v i` on `Fin d → Int`.
    2. `trace A` & `hsInner A B`: Matrix trace `∑_i A i i` and Hilbert–Schmidt
       inner product `Tr(Aᵀ B) = ∑_{i, j} A i j · B i j`.
    3. `orthogonal_hsInner_invariant`: Exact unitary/orthogonal invariance of
       the Hilbert–Schmidt inner product `Tr((U A)ᵀ (U B)) = Tr(Aᵀ B)` whenever
       `Uᵀ U = I`.
    4. `bessel_orthogonal_bound` (Cleared-Denominator Bessel / Gram Inequality):
       For any `M` nonzero pairwise-orthogonal vectors `v_0, ..., v_{M-1}` in
       `Int^d` with squared norms `‖v_k‖² = N_k > 0`, and any vector `w ∈ Int^d`,
         `∑_{k < M} (⟨w, v_k⟩² / ‖v_k‖²) ≤ ‖w‖²`
       (formalized cleanly for uniform squared norm `L > 0`:
         `∑_{k < M} ⟨w, v_k⟩² ≤ L · ‖w‖²`!).
    5. `holevo_orthogonal_packing_bound`: Summing Bessel's inequality over the
       `d` standard basis vectors `e_0, ..., e_{d-1}` proves:
         `M · L² = ∑_{k < M} ‖v_k‖² · L ≤ d · L²`,
       and cancelling `L² > 0` yields **`M ≤ d`**!
       In particular, `n` qubits (`d = 2^n`) can encode at most `2^n` perfectly
       distinguishable classical messages (`≤ n` bits)!
-/

namespace ComplexityTheory.HolevoBoundCore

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

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Euclidean inner product on `Fin d → Int`. -/
def inner {d : Nat} (u v : Fin d → Int) : Int :=
  sumL (List.finRange d) (fun i => u i * v i)

/-- Squared Euclidean norm `‖u‖² = ⟨u, u⟩`. -/
def normSq {d : Nat} (u : Fin d → Int) : Int := inner u u

/-- Matrix multiplication `(U * A)_{i, j} = ∑_k U_{i, k} A_{k, j}`. -/
def matMul {d : Nat} (U A : Fin d → Fin d → Int) : Fin d → Fin d → Int :=
  fun i j => sumL (List.finRange d) (fun k => U i k * A k j)

/-- Hilbert–Schmidt inner product `Tr(Aᵀ B) = ∑_{i, j} A_{i, j} B_{i, j}`. -/
def hsInner {d : Nat} (A B : Fin d → Fin d → Int) : Int :=
  sumL (List.finRange d) (fun i => sumL (List.finRange d) (fun j => A i j * B i j))

/-- A matrix `U` is orthogonal (`Uᵀ U = I`) iff `∑_i U_{i, k} U_{i, l} = δ_{k, l}`. -/
def IsOrthogonal {d : Nat} (U : Fin d → Fin d → Int) : Prop :=
  ∀ k l : Fin d, sumL (List.finRange d) (fun i => U i k * U i l) = if k == l then 1 else 0

private theorem sumL_finRange_delta {d : Nat} (k0 : Fin d) (f : Fin d → Int) :
    sumL (List.finRange d) (fun k => if k0 == k then f k else 0) = f k0 := by
  have aux : ∀ (l : List (Fin d)), l.Nodup →
      sumL l (fun k => if k0 == k then f k else 0) = if k0 ∈ l then f k0 else 0 := by
    intro l
    induction l with
    | nil => intro _; simp [sumL]
    | cons a t ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [sumL, ih hnd.2, List.mem_cons]
      by_cases hka : k0 = a
      · subst hka; have hnot : k0 ∉ t := hnd.1; simp [hnot]
      · simp [beq_false_of_ne hka, hka]
  have h1 := aux (List.finRange d) (List.nodup_finRange d)
  simpa [List.mem_finRange] using h1

/-- Theorem 1 (Unitary / Orthogonal Invariance of Hilbert–Schmidt Inner Product):
    If `U` is orthogonal (`Uᵀ U = I`), then `Tr((U A)ᵀ (U B)) = Tr(Aᵀ B)`. -/
theorem orthogonal_hsInner_invariant {d : Nat} (U A B : Fin d → Fin d → Int)
    (hU : IsOrthogonal U) :
    hsInner (matMul U A) (matMul U B) = hsInner A B := by
  unfold hsInner matMul
  -- Expand `(U A)_{i, j} * (U B)_{i, j}` and swap `i` innermost.
  have h1 : sumL (List.finRange d) (fun i => sumL (List.finRange d) (fun j =>
      sumL (List.finRange d) (fun k => U i k * A k j) *
      sumL (List.finRange d) (fun l => U i l * B l j))) =
      sumL (List.finRange d) (fun i => sumL (List.finRange d) (fun j =>
        sumL (List.finRange d) (fun k => sumL (List.finRange d) (fun l =>
          (U i k * U i l) * (A k j * B l j))))) := by
    apply sumL_congr; intro i _; apply sumL_congr; intro j _
    rw [← sumL_mul_right]
    apply sumL_congr; intro k _
    rw [← sumL_mul_left]
    apply sumL_congr; intro l _; ac_rfl
  rw [h1, sumL_swap]
  -- Now outer is `j`, inner is `i, k, l`.
  have h2 : sumL (List.finRange d) (fun j => sumL (List.finRange d) (fun i =>
      sumL (List.finRange d) (fun k => sumL (List.finRange d) (fun l =>
        (U i k * U i l) * (A k j * B l j))))) =
      sumL (List.finRange d) (fun j => sumL (List.finRange d) (fun k =>
        A k j * B k j)) := by
    apply sumL_congr; intro j _
    rw [sumL_swap]
    apply sumL_congr; intro k _
    rw [sumL_swap]
    have hinner : sumL (List.finRange d) (fun l => sumL (List.finRange d) (fun i =>
        (U i k * U i l) * (A k j * B l j))) =
        sumL (List.finRange d) (fun l => if k == l then A k j * B l j else 0) := by
      apply sumL_congr; intro l _
      rw [sumL_mul_right, hU k l]
      cases (k == l) <;> simp
    rw [hinner, sumL_finRange_delta k (fun l => A k j * B l j)]
  rw [h2, sumL_swap]

/-- Theorem 2 (Cleared-Denominator Bessel Inequality for Equal-Norm Orthogonal States):
    Let `v : Fin M → Fin d → Int` be pairwise orthogonal vectors all having squared
    norm `L` (`inner (v k) (v l) = if k == l then L else 0`). Then for EVERY
    `w : Fin d → Int`:
      `L · ∑_{k < M} ⟨w, v_k⟩² ≤ L² · ‖w‖²`
    (equivalently, when `L > 0`, `∑_{k < M} ⟨w, v_k⟩² ≤ L · ‖w‖²`)! -/
theorem bessel_orthogonal_bound {d M : Nat} (v : Fin M → Fin d → Int) (L : Int)
    (hL : 0 < L)
    (horth : ∀ k l : Fin M, inner (v k) (v l) = if k == l then L else 0)
    (w : Fin d → Int) :
    sumL (List.finRange M) (fun k => inner w (v k) * inner w (v k)) ≤ L * normSq w := by
  -- Consider the residual vector `r i = L * w i - ∑_{k < M} ⟨w, v_k⟩ * v_k i`.
  -- Its squared norm `‖r‖² ≥ 0` expands to `L² ‖w‖² - L ∑_k ⟨w, v_k⟩² ≥ 0`!
  let c (k : Fin M) : Int := inner w (v k)
  let r (i : Fin d) : Int := L * w i - sumL (List.finRange M) (fun k => c k * v k i)
  have hr_nn : 0 ≤ normSq r := by
    unfold normSq inner
    have aux : ∀ (l : List (Fin d)), 0 ≤ sumL l (fun i => r i * r i) := by
      intro l; induction l with
      | nil => exact Int.le_refl 0
      | cons a t ih => simp only [sumL]; have := sq_nonneg (r a); omega
    exact aux (List.finRange d)
  -- Expand `normSq r = L² * normSq w - L * ∑_k c k^2`.
  have hexp : normSq r = L * L * normSq w - L * sumL (List.finRange M) (fun k => c k * c k) := by
    unfold normSq inner r
    have h1 : sumL (List.finRange d) (fun i =>
        (L * w i - sumL (List.finRange M) (fun k => c k * v k i)) *
        (L * w i - sumL (List.finRange M) (fun k => c k * v k i))) =
        L * L * sumL (List.finRange d) (fun i => w i * w i) -
        2 * L * sumL (List.finRange d) (fun i => w i * sumL (List.finRange M) (fun k => c k * v k i)) +
        sumL (List.finRange d) (fun i =>
          sumL (List.finRange M) (fun k => c k * v k i) *
          sumL (List.finRange M) (fun l => c l * v l i)) := by
      have hterm : ∀ i : Fin d,
          (L * w i - sumL (List.finRange M) (fun k => c k * v k i)) *
          (L * w i - sumL (List.finRange M) (fun k => c k * v k i)) =
          L * L * (w i * w i) -
          2 * L * (w i * sumL (List.finRange M) (fun k => c k * v k i)) +
          sumL (List.finRange M) (fun k => c k * v k i) *
          sumL (List.finRange M) (fun l => c l * v l i) := by
        intro i
        let s := sumL (List.finRange M) (fun k => c k * v k i)
        change (L * w i - s) * (L * w i - s) = L * L * (w i * w i) - 2 * L * (w i * s) + s * s
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have ha : L * w i * (L * w i) = L * L * (w i * w i) := by ac_rfl
        have hb : L * w i * s = L * (w i * s) := by ac_rfl
        have hc : s * (L * w i) = L * (w i * s) := by ac_rfl
        have hd : 2 * L * (w i * s) = L * (w i * s) + L * (w i * s) := by
          have h2e : (2 : Int) = 1 + 1 := rfl
          rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul]
        rw [ha, hb, hc, hd]; omega
      rw [sumL_congr _ (fun i _ => hterm i), sumL_add, sumL_sub, sumL_mul_left, sumL_mul_left]
    -- Cross term: `∑_i w i * ∑_k c k * v k i = ∑_k c k^2`.
    have hcross : sumL (List.finRange d) (fun i => w i * sumL (List.finRange M) (fun k => c k * v k i)) =
        sumL (List.finRange M) (fun k => c k * c k) := by
      have ha : sumL (List.finRange d) (fun i => w i * sumL (List.finRange M) (fun k => c k * v k i)) =
          sumL (List.finRange d) (fun i => sumL (List.finRange M) (fun k => c k * (w i * v k i))) := by
        apply sumL_congr; intro i _
        rw [← sumL_mul_left]
        apply sumL_congr; intro k _; ac_rfl
      rw [ha, sumL_swap]
      apply sumL_congr; intro k _
      rw [sumL_mul_left]
      rfl
    -- Quadratic term: `∑_i (∑_k c k v k i)(∑_l c l v l i) = L * ∑_k c k^2`.
    have hquad : sumL (List.finRange d) (fun i =>
        sumL (List.finRange M) (fun k => c k * v k i) *
        sumL (List.finRange M) (fun l => c l * v l i)) =
        L * sumL (List.finRange M) (fun k => c k * c k) := by
      have ha : sumL (List.finRange d) (fun i =>
          sumL (List.finRange M) (fun k => c k * v k i) *
          sumL (List.finRange M) (fun l => c l * v l i)) =
          sumL (List.finRange d) (fun i =>
            sumL (List.finRange M) (fun k => sumL (List.finRange M) (fun l =>
              (c k * c l) * (v k i * v l i)))) := by
        apply sumL_congr; intro i _
        rw [← sumL_mul_right]
        apply sumL_congr; intro k _
        rw [← sumL_mul_left]
        apply sumL_congr; intro l _; ac_rfl
      rw [ha, sumL_swap]
      have hb : sumL (List.finRange M) (fun k => sumL (List.finRange d) (fun i =>
          sumL (List.finRange M) (fun l => (c k * c l) * (v k i * v l i)))) =
          sumL (List.finRange M) (fun k => L * (c k * c k)) := by
        apply sumL_congr; intro k _
        rw [sumL_swap]
        have hc : sumL (List.finRange M) (fun l => sumL (List.finRange d) (fun i =>
            (c k * c l) * (v k i * v l i))) =
            sumL (List.finRange M) (fun l => if k == l then L * (c k * c l) else 0) := by
          apply sumL_congr; intro l _
          rw [sumL_mul_left]
          change c k * c l * inner (v k) (v l) = _
          rw [horth k l]
          cases (k == l) with
          | true => simp; ac_rfl
          | false => simp
        rw [hc, sumL_finRange_delta k (fun l => L * (c k * c l))]
      rw [hb, sumL_mul_left]
    rw [h1, hcross, hquad]
    have h2 : 2 * L * sumL (List.finRange M) (fun k => c k * c k) =
        L * sumL (List.finRange M) (fun k => c k * c k) +
        L * sumL (List.finRange M) (fun k => c k * c k) := by
      have h2e : (2 : Int) = 1 + 1 := rfl
      rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [h2]; omega
  rw [hexp] at hr_nn
  have hmul : L * sumL (List.finRange M) (fun k => c k * c k) ≤ L * (L * normSq w) := by
    rw [← Int.mul_assoc]; omega
  -- Cancel `L > 0`
  change sumL (List.finRange M) (fun k => c k * c k) ≤ L * normSq w
  apply Classical.byContradiction
  intro hgt
  have hlt : L * normSq w < sumL (List.finRange M) (fun k => c k * c k) := by omega
  have hdiff_pos : 0 < sumL (List.finRange M) (fun k => c k * c k) - L * normSq w := by omega
  have hprod_pos : 0 < L * (sumL (List.finRange M) (fun k => c k * c k) - L * normSq w) :=
    Int.mul_pos hL hdiff_pos
  rw [Int.mul_sub] at hprod_pos
  omega

/-- Theorem 3 (Holevo Orthogonal State Packing Capacity Bound, 1973):
    In a `d`-dimensional space, at most `d` equal-norm (`L > 0`) mutually
    orthogonal quantum states can be packed (`M ≤ d`).
    For `n` qubits (`d = 2^n`), at most `2^n` classical messages (`n` bits) can
    be encoded with zero-error distinguishability! -/
theorem holevo_orthogonal_packing_bound {d M : Nat} (v : Fin M → Fin d → Int) (L : Int)
    (hL : 0 < L)
    (horth : ∀ k l : Fin M, inner (v k) (v l) = if k == l then L else 0) :
    M ≤ d := by
  -- Apply Bessel's inequality to each standard basis vector `e_i` and sum over `i < d`.
  let e (i : Fin d) : Fin d → Int := fun j => if i == j then 1 else 0
  have he_inner : ∀ (i : Fin d) (u : Fin d → Int), inner (e i) u = u i := by
    intro i u
    unfold inner e
    have h1 : sumL (List.finRange d) (fun j => (if i == j then (1 : Int) else 0) * u j) =
        sumL (List.finRange d) (fun j => if i == j then u j else 0) := by
      apply sumL_congr; intro j _; cases (i == j) <;> simp
    rw [h1, sumL_finRange_delta i u]
  have he_norm : ∀ i : Fin d, normSq (e i) = 1 := by
    intro i; unfold normSq; rw [he_inner i (e i)]; simp [e]
  have hsum_le : sumL (List.finRange d) (fun i =>
      sumL (List.finRange M) (fun k => inner (e i) (v k) * inner (e i) (v k))) ≤
      sumL (List.finRange d) (fun _ => L) := by
    have aux : ∀ (l : List (Fin d)) (f g : Fin d → Int), (∀ i ∈ l, f i ≤ g i) → sumL l f ≤ sumL l g := by
      intro l f g h; induction l with
      | nil => exact Int.le_refl 0
      | cons a t ih =>
        simp only [sumL]; have h1 := h a List.mem_cons_self
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx)); omega
    apply aux; intro i _
    have hb := bessel_orthogonal_bound v L hL horth (e i)
    rw [he_norm i, Int.mul_one] at hb
    exact hb
  -- LHS = `∑_i ∑_k v_k(i)^2 = ∑_k ‖v_k‖² = M * L`; RHS = `d * L`.
  have hlhs : sumL (List.finRange d) (fun i =>
      sumL (List.finRange M) (fun k => inner (e i) (v k) * inner (e i) (v k))) =
      (M : Int) * L := by
    rw [sumL_swap]
    have h1 : sumL (List.finRange M) (fun k => sumL (List.finRange d) (fun i =>
        inner (e i) (v k) * inner (e i) (v k))) =
        sumL (List.finRange M) (fun _ => L) := by
      apply sumL_congr; intro k _
      have h2 : sumL (List.finRange d) (fun i => inner (e i) (v k) * inner (e i) (v k)) =
          inner (v k) (v k) := by
        change sumL (List.finRange d) (fun i => inner (e i) (v k) * inner (e i) (v k)) =
          sumL (List.finRange d) (fun i => v k i * v k i)
        apply sumL_congr; intro i _; rw [he_inner i (v k)]
      rw [h2, horth k k]; simp
    rw [h1, sumL_const, List.length_finRange]
  rw [hlhs, sumL_const, List.length_finRange] at hsum_le
  -- Cancel `L > 0` from `(M : Int) * L ≤ (d : Int) * L`.
  apply Classical.byContradiction
  intro hgt
  have hlt : (d : Int) < (M : Int) := by omega
  have hpos : 0 < ((M : Int) - (d : Int)) * L := Int.mul_pos (by omega) hL
  rw [Int.sub_mul] at hpos
  omega

end ComplexityTheory.HolevoBoundCore

#print axioms ComplexityTheory.HolevoBoundCore.orthogonal_hsInner_invariant
#print axioms ComplexityTheory.HolevoBoundCore.bessel_orthogonal_bound
#print axioms ComplexityTheory.HolevoBoundCore.holevo_orthogonal_packing_bound
