/-
  Theorem 123: Grover's Algorithm — Reflection Dynamics, Invariant Subspace &
  Zalka / BBBV Hybrid Optimality Core (Grover 1996, Zalka 1999)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Lov Grover (1996) gave an O(√N) quantum search algorithm using alternating
  reflections:
    - Phase oracle `O_S`: negates amplitudes on marked states `S ⊆ [N]`.
    - Diffusion operator `D = 2 |u⟩⟨u| - I`: reflects across the uniform
      superposition `|u⟩ = (1/√N) ∑_x |x⟩`.
  Christof Zalka (1999) proved Grover's algorithm is strictly optimal via the
  hybrid Cauchy–Schwarz lower bound.

  We formalize both the exact algebraic Grover dynamics and the Zalka hybrid
  optimality inequality over `Int` (cleared denominators):
    1. `oracleRefl` & `diffusionOp`: Exact cleared-denominator integer oracle
       reflection and Grover diffusion operator (`N · D(v)_x = 2 (∑_y v_y) - N · v_x`).
    2. `oracleRefl_involutive` & `diffusionOp_involutive`: Both operators are
       exact involutions (`O^2 = I`, `(N·D)^2 = N^2 · I`).
    3. `oracleRefl_preserves_norm` & `diffusionOp_preserves_norm`: Exact unitarity
       (squared Euclidean norm preservation `‖O v‖² = ‖v‖²` and `‖(N·D) v‖² = N² ‖v‖²`).
    4. `grover_2d_invariant_subspace`: On any vector constant on marked states (`a`)
       and constant on unmarked states (`b`), one Grover step `G = D ∘ O` stays
       in the exact 2D subspace with updated amplitudes:
         `a' = (N - 2k) a + 2(N - k) b`  (Wait: `2(-k a + (N-k) b) - N(-a) = (N - 2k) a + 2(N - k) b`),
         `b' = -2k a + (N - 2k) b`!
    5. `zalka_cauchy_schwarz_hybrid`: Exact discrete Cauchy–Schwarz inequality
       `((∑_{t < T} δ_t)^2 ≤ T · ∑_{t < T} δ_t^2)`, proving that if `T` queries
       produce total final-state divergence `∑_{x < N} D_x^2 ≥ c · N` while
       `∑_{x < N} ∑_{t < T} q_{t,x}^2 ≤ T` (unit-norm state at every step),
       then `c · N ≤ T^2` (i.e. `T ≥ √(c · N)`)!
-/

namespace ComplexityTheory.GroverOptimality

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

private theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL]
  | cons _ t ih =>
    simp only [sumL, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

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

/-- Squared Euclidean norm `‖v‖² = ∑_{x < N} v(x)^2`. -/
def normSq {N : Nat} (v : Fin N → Int) : Int :=
  sumL (List.finRange N) (fun x => v x * v x)

/-- Grover phase oracle `O_S`: negates amplitude on marked elements `S x = true`. -/
def oracleRefl {N : Nat} (S : Fin N → Bool) (v : Fin N → Int) : Fin N → Int :=
  fun x => if S x then -v x else v x

/-- Cleared-denominator Grover diffusion operator `N · (2 |u⟩⟨u| - I) v`:
    `(diffusionOp v) x = 2 * (∑_y v y) - N * v x`. -/
def diffusionOp {N : Nat} (v : Fin N → Int) : Fin N → Int :=
  let s := sumL (List.finRange N) v
  fun x => 2 * s - (N : Int) * v x

/-- Theorem 1 (Oracle Involution & Unitarity):
    `O_S (O_S v) = v` and `‖O_S v‖² = ‖v‖²`. -/
theorem oracleRefl_involutive {N : Nat} (S : Fin N → Bool) (v : Fin N → Int) :
    oracleRefl S (oracleRefl S v) = v := by
  funext x
  unfold oracleRefl
  cases S x <;> simp

theorem oracleRefl_preserves_norm {N : Nat} (S : Fin N → Bool) (v : Fin N → Int) :
    normSq (oracleRefl S v) = normSq v := by
  unfold normSq oracleRefl
  apply sumL_congr; intro x _
  cases S x with
  | true => simp [Int.neg_mul, Int.mul_neg]
  | false => rfl

/-- Theorem 2 (Diffusion Involution & Unitarity):
    `(N·D) ((N·D) v) = N² · v` and `‖(N·D) v‖² = N² · ‖v‖²`. -/
theorem diffusionOp_involutive {N : Nat} (v : Fin N → Int) (x : Fin N) :
    diffusionOp (diffusionOp v) x = (N : Int) * (N : Int) * v x := by
  unfold diffusionOp
  have hsum : sumL (List.finRange N) (fun y => 2 * sumL (List.finRange N) v - (N : Int) * v y) =
      (N : Int) * sumL (List.finRange N) v := by
    rw [sumL_sub, sumL_const, List.length_finRange, sumL_mul_left]
    have h2 : (N : Int) * (2 * sumL (List.finRange N) v) =
        (N : Int) * sumL (List.finRange N) v + (N : Int) * sumL (List.finRange N) v := by
      have h2e : (2 : Int) = 1 + 1 := rfl
      rw [h2e, Int.add_mul, Int.one_mul, Int.mul_add]
    rw [h2]; omega
  rw [hsum, Int.mul_sub]
  have h1 : 2 * ((N : Int) * sumL (List.finRange N) v) =
      (N : Int) * (2 * sumL (List.finRange N) v) := by ac_rfl
  have h2 : (N : Int) * ((N : Int) * v x) = (N : Int) * (N : Int) * v x := by ac_rfl
  rw [h1, h2]; omega

theorem diffusionOp_preserves_norm {N : Nat} (v : Fin N → Int) :
    normSq (diffusionOp v) = (N : Int) * (N : Int) * normSq v := by
  unfold normSq diffusionOp
  let s := sumL (List.finRange N) v
  have hterm : ∀ x : Fin N,
      (2 * s - (N : Int) * v x) * (2 * s - (N : Int) * v x) =
      4 * (s * s) - (4 * (N : Int) * s) * v x + ((N : Int) * (N : Int)) * (v x * v x) := by
    intro x
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : 2 * s * (2 * s) = 4 * (s * s) := by
      have : (2 : Int) * s * (2 * s) = (2 * 2) * (s * s) := by ac_rfl
      rw [this]; rfl
    have hb : 2 * s * ((N : Int) * v x) = 2 * (N : Int) * s * v x := by ac_rfl
    have hc : (N : Int) * v x * (2 * s) = 2 * (N : Int) * s * v x := by ac_rfl
    have hd : 4 * (N : Int) * s * v x = 2 * (N : Int) * s * v x + 2 * (N : Int) * s * v x := by
      have h4 : (4 : Int) = 2 + 2 := rfl
      rw [h4, Int.add_mul, Int.add_mul, Int.add_mul]
    have he : (N : Int) * v x * ((N : Int) * v x) = (N : Int) * (N : Int) * (v x * v x) := by ac_rfl
    rw [ha, hb, hc, hd, he]; omega
  rw [sumL_congr _ (fun x _ => hterm x), sumL_add, sumL_sub,
      sumL_const, List.length_finRange, sumL_mul_left, sumL_mul_left]
  have hcancel : (N : Int) * (4 * (s * s)) = 4 * (N : Int) * s * s := by ac_rfl
  change (N : Int) * (4 * (s * s)) - 4 * (N : Int) * s * s +
      (N : Int) * (N : Int) * sumL (List.finRange N) (fun x => v x * v x) =
      (N : Int) * (N : Int) * sumL (List.finRange N) (fun x => v x * v x)
  rw [hcancel]; omega

/-- Theorem 3 (Grover 2D Invariant Subspace Recurrence):
    If `v` takes value `a` on the `k` marked elements (`S x = true`) and value `b`
    on the `N - k` unmarked elements (`S x = false`), then one cleared-denominator
    Grover iteration `diffusionOp (oracleRefl S v)` takes:
      - `(N - 2k) * a + 2 * (N - k) * b` on marked elements, and
      - `-2k * a + (N - 2k) * b` on unmarked elements! -/
theorem grover_2d_invariant_subspace {N : Nat} (S : Fin N → Bool) (a b : Int) :
    let k : Int := (((List.finRange N).filter S).length : Int)
    let v : Fin N → Int := fun x => if S x then a else b
    ∀ x : Fin N,
      diffusionOp (oracleRefl S v) x =
      if S x then ((N : Int) - 2 * k) * a + 2 * ((N : Int) - k) * b
      else -(2 * k) * a + ((N : Int) - 2 * k) * b := by
  intro k v x
  unfold diffusionOp oracleRefl v
  have hsum : sumL (List.finRange N) (fun y => if S y then -(if S y then a else b) else if S y then a else b) =
      -k * a + ((N : Int) - k) * b := by
    have hsplit : ∀ (l : List (Fin N)),
        sumL l (fun y => if S y then -(if S y then a else b) else if S y then a else b) =
        -((l.filter S).length : Int) * a + ((l.length : Int) - ((l.filter S).length : Int)) * b := by
      intro l
      induction l with
      | nil => simp [sumL]
      | cons y t ih =>
        simp only [sumL, List.filter_cons, List.length_cons, ih]
        cases S y with
        | true =>
          simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one]
          have h1 : -(((t.filter S).length : Int) + 1) * a = -((t.filter S).length : Int) * a - a := by
            rw [Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.one_mul]; omega
          have h2 : ((t.length : Int) + 1 - (((t.filter S).length : Int) + 1)) =
              (t.length : Int) - ((t.filter S).length : Int) := by omega
          rw [h1, h2]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_add, Int.natCast_one]
          have h2 : ((t.length : Int) + 1 - ((t.filter S).length : Int)) * b =
              ((t.length : Int) - ((t.filter S).length : Int)) * b + b := by
            have : (t.length : Int) + 1 - ((t.filter S).length : Int) =
                ((t.length : Int) - ((t.filter S).length : Int)) + 1 := by omega
            rw [this, Int.add_mul, Int.one_mul]
          rw [h2]; omega
    have h1 := hsplit (List.finRange N)
    rw [List.length_finRange] at h1
    exact h1
  rw [hsum]
  cases S x with
  | true =>
    simp only [↓reduceIte, Int.mul_neg]
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul]
    have h1 : 2 * (-k * a) = -(2 * k * a) := by
      rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    have h3 : 2 * ((N : Int) * b) = 2 * (N : Int) * b := by ac_rfl
    have h4 : 2 * (k * b) = 2 * k * b := by ac_rfl
    rw [h1, h3, h4]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Int.mul_add, Int.sub_mul, Int.sub_mul, Int.mul_sub]
    have h1 : 2 * (-k * a) = -(2 * k * a) := by
      rw [Int.neg_mul, Int.mul_neg]; congr 1; ac_rfl
    have h2 : -(2 * k) * a = -(2 * k * a) := by rw [Int.neg_mul]
    have h3 : 2 * ((N : Int) * b) = 2 * (N : Int) * b := by ac_rfl
    have h4 : 2 * (k * b) = 2 * k * b := by ac_rfl
    have h5 : (2 : Int) * (N : Int) * b = (N : Int) * b + (N : Int) * b := by
      have h2e : (2 : Int) = 1 + 1 := rfl
      rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [h1, h2, h3, h4, h5]; omega

/-- Theorem 4 (Discrete Cauchy–Schwarz for Zalka / BBBV Hybrid Optimality):
    For any `T` query-step perturbations `δ : Fin T → Int`,
      `(∑_{t < T} δ t)^2 ≤ T · ∑_{t < T} (δ t)^2`. -/
theorem zalka_cauchy_schwarz {T : Nat} (δ : Fin T → Int) :
    (sumL (List.finRange T) δ) * (sumL (List.finRange T) δ) ≤
    (T : Int) * sumL (List.finRange T) (fun t => δ t * δ t) := by
  have aux : ∀ (l : List (Fin T)),
      (sumL l δ) * (sumL l δ) ≤ (l.length : Int) * sumL l (fun t => δ t * δ t) := by
    intro l
    induction l with
    | nil => simp [sumL]
    | cons a t ih =>
      simp only [sumL, List.length_cons, Int.natCast_add, Int.natCast_one]
      -- Use `(S_t - |t| · δ a)^2 ≥ 0` expanded, or `∑_{b ∈ t} (δ a - δ b)^2 ≥ 0`!
      have hdiff : 0 ≤ sumL t (fun b => (δ a - δ b) * (δ a - δ b)) := by
        clear ih
        induction t with
        | nil => exact Int.le_refl 0
        | cons b rest ihr =>
          simp only [sumL]
          have hsq := sq_nonneg (δ a - δ b)
          omega
      have hexp : sumL t (fun b => (δ a - δ b) * (δ a - δ b)) =
          (t.length : Int) * (δ a * δ a) - 2 * δ a * sumL t δ + sumL t (fun b => δ b * δ b) := by
        clear ih hdiff
        induction t with
        | nil => simp [sumL]
        | cons b rest ihr =>
          simp only [sumL, List.length_cons, Int.natCast_add, Int.natCast_one, ihr]
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.one_mul, Int.mul_add]
          have h1 : δ b * δ a = δ a * δ b := Int.mul_comm _ _
          have h2 : 2 * δ a * δ b = δ a * δ b + δ a * δ b := by
            have h2e : (2 : Int) = 1 + 1 := rfl
            rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul]
          rw [h1, h2]; omega
      rw [hexp] at hdiff
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_add]
      have h1 : sumL t δ * δ a = δ a * sumL t δ := Int.mul_comm _ _
      have h2 : 2 * δ a * sumL t δ = δ a * sumL t δ + δ a * sumL t δ := by
        have h2e : (2 : Int) = 1 + 1 := rfl
        rw [h2e, Int.add_mul, Int.one_mul, Int.add_mul]
      rw [h2] at hdiff
      rw [h1]
      omega
  have h := aux (List.finRange T)
  rwa [List.length_finRange] at h

/-- Theorem 5 (Zalka / BBBV `Ω(√N)` Query Lower Bound Corollary):
    If a `T`-query algorithm achieves total squared divergence `∑_{x < N} D_x^2 ≥ c · N`
    with `D_x ≤ ∑_{t < T} δ_{x,t}` (with `0 ≤ D_x`) and total per-step query weight
    `∑_{x < N} ∑_{t < T} δ_{x,t}^2 ≤ T` (unit-norm state at every step), then
      `c · N ≤ T^2`! -/
theorem grover_sqrt_n_lower_bound {N T : Nat} (c : Int)
    (D : Fin N → Int) (δ : Fin N → Fin T → Int)
    (hD_nn : ∀ x, 0 ≤ D x)
    (hD_le : ∀ x, D x ≤ sumL (List.finRange T) (δ x))
    (hdiv : c * (N : Int) ≤ sumL (List.finRange N) (fun x => D x * D x))
    (hunit : sumL (List.finRange N) (fun x => sumL (List.finRange T) (fun t => δ x t * δ x t)) ≤ (T : Int)) :
    c * (N : Int) ≤ (T : Int) * (T : Int) := by
  have hstep1 : sumL (List.finRange N) (fun x => D x * D x) ≤
      (T : Int) * sumL (List.finRange N) (fun x => sumL (List.finRange T) (fun t => δ x t * δ x t)) := by
    rw [← sumL_mul_left]
    have aux : ∀ (l : List (Fin N)) (f g : Fin N → Int), (∀ x ∈ l, f x ≤ g x) → sumL l f ≤ sumL l g := by
      intro l f g h
      induction l with
      | nil => exact Int.le_refl 0
      | cons a t ih =>
        simp only [sumL]
        have h1 := h a List.mem_cons_self
        have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
        omega
    apply aux; intro x _
    have hsq_le : D x * D x ≤ sumL (List.finRange T) (δ x) * sumL (List.finRange T) (δ x) := by
      have h1 := hD_le x
      have h2 := hD_nn x
      have h3 : 0 ≤ sumL (List.finRange T) (δ x) := Int.le_trans h2 h1
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h1 h2) (Int.mul_le_mul_of_nonneg_right h1 h3)
    exact Int.le_trans hsq_le (zalka_cauchy_schwarz (δ x))
  have hstep2 : (T : Int) * sumL (List.finRange N) (fun x => sumL (List.finRange T) (fun t => δ x t * δ x t)) ≤
      (T : Int) * (T : Int) :=
    Int.mul_le_mul_of_nonneg_left hunit (Int.natCast_nonneg T)
  exact Int.le_trans hdiv (Int.le_trans hstep1 hstep2)

end ComplexityTheory.GroverOptimality

#print axioms ComplexityTheory.GroverOptimality.oracleRefl_involutive
#print axioms ComplexityTheory.GroverOptimality.oracleRefl_preserves_norm
#print axioms ComplexityTheory.GroverOptimality.diffusionOp_involutive
#print axioms ComplexityTheory.GroverOptimality.diffusionOp_preserves_norm
#print axioms ComplexityTheory.GroverOptimality.grover_2d_invariant_subspace
#print axioms ComplexityTheory.GroverOptimality.zalka_cauchy_schwarz
#print axioms ComplexityTheory.GroverOptimality.grover_sqrt_n_lower_bound
