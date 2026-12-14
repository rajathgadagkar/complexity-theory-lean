/-!
# Theorem 181: Linear Programming Weak Duality & Complementary Slackness

## Formalized Results
1. `lp_weak_duality`: For any primal-feasible `x ≥ 0` (`A x ≤ b`) and dual-feasible `y ≥ 0`
   (`Aᵀ y ≥ c`), the primal objective never exceeds the dual objective: `⟨c, x⟩ ≤ ⟨b, y⟩`.
2. `lp_duality_optimality_cert`: Equal objectives `⟨c, x⟩ = ⟨b, y⟩` certify global optimality
   of both `x` (primal) and `y` (dual).
3. `complementary_slackness_iff`: For primal-feasible `x` and dual-feasible `y`,
   `⟨c, x⟩ = ⟨b, y⟩` holds if and only if both primal and dual complementary slackness hold:
   - `∀ i, y i = 0 ∨ (A x)_i = b_i`
   - `∀ j, x j = 0 ∨ (Aᵀ y)_j = c_j`
-/

namespace ComplexityTheory.LPDuality

/-- Integer sum over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

/-- Dot product of two integer vectors. -/
def dot {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

/-- Matrix-vector product `(A x)_i = ∑_j A i j * x j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (x : Fin n → Int) (i : Fin m) : Int :=
  sumFin (fun j => A i j * x j)

/-- Transposed matrix-vector product `(Aᵀ y)_j = ∑_i A i j * y i`. -/
def matTVec {m n : Nat} (A : Fin m → Fin n → Int) (y : Fin m → Int) (j : Fin n) : Int :=
  sumFin (fun i => A i j * y i)

/-- A standard-form integer linear program: maximize `⟨c, x⟩` s.t. `A x ≤ b`, `x ≥ 0`. -/
structure LP (m n : Nat) where
  A : Fin m → Fin n → Int
  b : Fin m → Int
  c : Fin n → Int

/-- Primal feasibility: `x ≥ 0` and `A x ≤ b`. -/
def PrimalFeasible {m n : Nat} (P : LP m n) (x : Fin n → Int) : Prop :=
  (∀ j, 0 ≤ x j) ∧ (∀ i, matVec P.A x i ≤ P.b i)

/-- Dual feasibility: `y ≥ 0` and `Aᵀ y ≥ c`. -/
def DualFeasible {m n : Nat} (P : LP m n) (y : Fin m → Int) : Prop :=
  (∀ i, 0 ≤ y i) ∧ (∀ j, P.c j ≤ matTVec P.A y j)

/-! ### Elementary `sumFin` algebra -/

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem foldl_sum_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x + g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    omega

private theorem foldl_sum_sub {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun x => f x - g x), foldl_add_shift t f, foldl_add_shift t g, ih]
    omega

private theorem foldl_sum_mul_left {α : Type} (l : List α) (k : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + k * f x) 0 = k * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun x => k * f x), foldl_add_shift t f, ih, Int.mul_add]

private theorem foldl_sum_mul_right {α : Type} (l : List α) (k : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + f x * k) 0 = l.foldl (fun acc x => acc + f x) 0 * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift t (fun x => f x * k), foldl_add_shift t f, ih, Int.add_mul]

private theorem foldl_sum_congr {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t f, foldl_add_shift t g, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_sum_nonneg {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem foldl_sum_eq_zero_iff {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    l.foldl (fun acc x => acc + f x) 0 = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift]
    have ha := h a (List.mem_cons_self ..)
    have ht := foldl_sum_nonneg t f (fun x hx => h x (List.mem_cons_of_mem a hx))
    constructor
    · intro hsum x hx
      have hfa : f a = 0 := by omega
      have htsum : t.foldl (fun acc x => acc + f x) 0 = 0 := by omega
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hfa
      · exact (ih (fun y hy => h y (List.mem_cons_of_mem a hy))).mp htsum x hxt
    · intro hall
      have hfa : f a = 0 := hall a (List.mem_cons_self ..)
      have htsum : t.foldl (fun acc x => acc + f x) 0 = 0 :=
        (ih (fun y hy => h y (List.mem_cons_of_mem a hy))).mpr
          (fun y hy => hall y (List.mem_cons_of_mem a hy))
      omega

private theorem foldl_sum_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Int) :
    l₁.foldl (fun acc a => acc + l₂.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
      l₂.foldl (fun acc b => acc + l₁.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction l₁ with
  | nil =>
    simp only [List.foldl_nil]
    symm
    induction l₂ with
    | nil => rfl
    | cons b bs ihb =>
      simp only [List.foldl_cons]
      rw [foldl_add_shift bs (fun _ => (0 : Int)), ihb]
      omega
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [foldl_add_shift t (fun a => l₂.foldl (fun acc2 b => acc2 + f a b) 0), ih]
    clear ih
    have hsplit : ∀ (m : List β),
        m.foldl (fun acc b => acc + (f a b + t.foldl (fun acc2 a' => acc2 + f a' b) 0)) 0 =
        m.foldl (fun acc b => acc + f a b) 0 +
          m.foldl (fun acc b => acc + t.foldl (fun acc2 a' => acc2 + f a' b) 0) 0 :=
      fun m => foldl_sum_add m (fun b => f a b) (fun b => t.foldl (fun acc2 a' => acc2 + f a' b) 0)
    have hcongr : ∀ (m : List β),
        m.foldl (fun acc b => acc + t.foldl (fun acc2 a' => acc2 + f a' b) (0 + f a b)) 0 =
        m.foldl (fun acc b => acc + (f a b + t.foldl (fun acc2 a' => acc2 + f a' b) 0)) 0 := by
      intro m
      induction m with
      | nil => rfl
      | cons b bs ihm =>
        simp only [List.foldl_cons]
        rw [foldl_add_shift bs (fun b => t.foldl (fun acc2 a' => acc2 + f a' b) (0 + f a b)),
            foldl_add_shift bs (fun b => f a b + t.foldl (fun acc2 a' => acc2 + f a' b) 0),
            ihm, foldl_add_shift t (fun a' => f a' b) (0 + f a b)]
        omega
    rw [hcongr l₂, hsplit l₂]
    omega

/-- Bilinear transpose identity: `⟨y, A x⟩ = ⟨Aᵀ y, x⟩`. -/
theorem dot_matVec_eq_dot_matTVec {m n : Nat} (A : Fin m → Fin n → Int)
    (x : Fin n → Int) (y : Fin m → Int) :
    dot y (matVec A x) = dot (matTVec A y) x := by
  unfold dot matVec matTVec sumFin
  have hlhs := foldl_sum_congr (List.finRange m)
    (fun i => y i * (List.finRange n).foldl (fun acc2 j => acc2 + A i j * x j) 0)
    (fun i => (List.finRange n).foldl (fun acc2 j => acc2 + y i * (A i j * x j)) 0)
    (fun i _ => (foldl_sum_mul_left (List.finRange n) (y i) (fun j => A i j * x j)).symm)
  have hrhs := foldl_sum_congr (List.finRange n)
    (fun j => (List.finRange m).foldl (fun acc2 i => acc2 + A i j * y i) 0 * x j)
    (fun j => (List.finRange m).foldl (fun acc2 i => acc2 + y i * (A i j * x j)) 0)
    (fun j _ => by
      rw [← foldl_sum_mul_right (List.finRange m) (x j) (fun i => A i j * y i)]
      exact foldl_sum_congr (List.finRange m) (fun i => A i j * y i * x j) (fun i => y i * (A i j * x j))
        (fun i _ => by rw [Int.mul_comm (A i j) (y i), Int.mul_assoc]))
  rw [hlhs, hrhs]
  exact foldl_sum_comm (List.finRange m) (List.finRange n) (fun i j => y i * (A i j * x j))

/-- Exact duality gap decomposition:
    `⟨b, y⟩ - ⟨c, x⟩ = ∑_i y_i (b_i - (A x)_i) + ∑_j x_j ((Aᵀ y)_j - c_j)`. -/
theorem duality_gap_identity {m n : Nat} (P : LP m n) (x : Fin n → Int) (y : Fin m → Int) :
    dot P.b y - dot P.c x =
      sumFin (fun i => y i * (P.b i - matVec P.A x i)) +
      sumFin (fun j => x j * (matTVec P.A y j - P.c j)) := by
  have h1 : sumFin (fun i => y i * (P.b i - matVec P.A x i)) = dot P.b y - dot y (matVec P.A x) := by
    unfold dot sumFin
    rw [foldl_sum_congr (List.finRange m)
      (fun i => y i * (P.b i - matVec P.A x i))
      (fun i => P.b i * y i - y i * matVec P.A x i)
      (fun i _ => by rw [Int.mul_sub, Int.mul_comm (y i) (P.b i)])]
    exact foldl_sum_sub (List.finRange m) (fun i => P.b i * y i) (fun i => y i * matVec P.A x i)
  have h2 : sumFin (fun j => x j * (matTVec P.A y j - P.c j)) = dot (matTVec P.A y) x - dot P.c x := by
    unfold dot sumFin
    rw [foldl_sum_congr (List.finRange n)
      (fun j => x j * (matTVec P.A y j - P.c j))
      (fun j => matTVec P.A y j * x j - P.c j * x j)
      (fun j _ => by rw [Int.mul_sub, Int.mul_comm (x j) (matTVec P.A y j), Int.mul_comm (x j) (P.c j)])]
    exact foldl_sum_sub (List.finRange n) (fun j => matTVec P.A y j * x j) (fun j => P.c j * x j)
  have htr := dot_matVec_eq_dot_matTVec P.A x y
  omega

/-- **Theorem 181a (LP Weak Duality)**: For any primal-feasible `x` and dual-feasible `y`,
    `⟨c, x⟩ ≤ ⟨b, y⟩`. -/
theorem lp_weak_duality {m n : Nat} (P : LP m n) (x : Fin n → Int) (y : Fin m → Int)
    (hx : PrimalFeasible P x) (hy : DualFeasible P y) :
    dot P.c x ≤ dot P.b y := by
  have hgap := duality_gap_identity P x y
  have h1 : 0 ≤ sumFin (fun i => y i * (P.b i - matVec P.A x i)) :=
    foldl_sum_nonneg _ _ (fun i _ => Int.mul_nonneg (hy.1 i) (by have := hx.2 i; omega))
  have h2 : 0 ≤ sumFin (fun j => x j * (matTVec P.A y j - P.c j)) :=
    foldl_sum_nonneg _ _ (fun j _ => Int.mul_nonneg (hx.1 j) (by have := hy.2 j; omega))
  omega

/-- **Theorem 181b (Zero-Gap Optimality Certificate)**: Equal primal and dual objectives
    certify that `x` maximizes the primal and `y` minimizes the dual. -/
theorem lp_duality_optimality_cert {m n : Nat} (P : LP m n) (x : Fin n → Int) (y : Fin m → Int)
    (hx : PrimalFeasible P x) (hy : DualFeasible P y) (heq : dot P.c x = dot P.b y) :
    (∀ x', PrimalFeasible P x' → dot P.c x' ≤ dot P.c x) ∧
    (∀ y', DualFeasible P y' → dot P.b y ≤ dot P.b y') := by
  constructor
  · intro x' hx'
    have := lp_weak_duality P x' y hx' hy
    omega
  · intro y' hy'
    have := lp_weak_duality P x y' hx hy'
    omega

/-- **Theorem 181c (Complementary Slackness Characterization)**:
    For primal-feasible `x` and dual-feasible `y`, `⟨c, x⟩ = ⟨b, y⟩` iff both
    primal and dual complementary slackness conditions hold. -/
theorem complementary_slackness_iff {m n : Nat} (P : LP m n) (x : Fin n → Int) (y : Fin m → Int)
    (hx : PrimalFeasible P x) (hy : DualFeasible P y) :
    dot P.c x = dot P.b y ↔
      (∀ i, y i = 0 ∨ matVec P.A x i = P.b i) ∧
      (∀ j, x j = 0 ∨ matTVec P.A y j = P.c j) := by
  have hgap := duality_gap_identity P x y
  have hnn1 : ∀ i ∈ List.finRange m, 0 ≤ y i * (P.b i - matVec P.A x i) :=
    fun i _ => Int.mul_nonneg (hy.1 i) (by have := hx.2 i; omega)
  have hnn2 : ∀ j ∈ List.finRange n, 0 ≤ x j * (matTVec P.A y j - P.c j) :=
    fun j _ => Int.mul_nonneg (hx.1 j) (by have := hy.2 j; omega)
  have h1 : 0 ≤ sumFin (fun i => y i * (P.b i - matVec P.A x i)) := foldl_sum_nonneg _ _ hnn1
  have h2 : 0 ≤ sumFin (fun j => x j * (matTVec P.A y j - P.c j)) := foldl_sum_nonneg _ _ hnn2
  constructor
  · intro heq
    have hz1 : sumFin (fun i => y i * (P.b i - matVec P.A x i)) = 0 := by omega
    have hz2 : sumFin (fun j => x j * (matTVec P.A y j - P.c j)) = 0 := by omega
    have ha1 := (foldl_sum_eq_zero_iff _ _ hnn1).mp hz1
    have ha2 := (foldl_sum_eq_zero_iff _ _ hnn2).mp hz2
    constructor
    · intro i
      have hmul := ha1 i (List.mem_finRange i)
      rcases Int.mul_eq_zero.mp hmul with h0 | h0
      · left; exact h0
      · right; omega
    · intro j
      have hmul := ha2 j (List.mem_finRange j)
      rcases Int.mul_eq_zero.mp hmul with h0 | h0
      · left; exact h0
      · right; omega
  · rintro ⟨hcs1, hcs2⟩
    have hz1 : sumFin (fun i => y i * (P.b i - matVec P.A x i)) = 0 :=
      (foldl_sum_eq_zero_iff _ _ hnn1).mpr fun i _ => by
        rcases hcs1 i with h0 | h0
        · rw [h0, Int.zero_mul]
        · rw [h0, Int.sub_self, Int.mul_zero]
    have hz2 : sumFin (fun j => x j * (matTVec P.A y j - P.c j)) = 0 :=
      (foldl_sum_eq_zero_iff _ _ hnn2).mpr fun j _ => by
        rcases hcs2 j with h0 | h0
        · rw [h0, Int.zero_mul]
        · rw [h0, Int.sub_self, Int.mul_zero]
    omega

#print axioms lp_weak_duality
#print axioms lp_duality_optimality_cert
#print axioms complementary_slackness_iff

end ComplexityTheory.LPDuality
