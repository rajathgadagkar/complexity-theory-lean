/-
  Theorem 141: Discrete Cheeger's Inequality (λ₂ / 2 ≤ h(G), 1984 / 1985)
  ========================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the spectral-to-expansion direction of the Discrete Cheeger
  Inequality (Dodziuk 1984; Alon–Milman 1985) for finite `d`-regular graphs:
    1. `centered_indicator_orthog`: For any cut `S : Fin n → Bool`, the centered
       indicator `f_S(v) = if S v then n - |S| else -|S|` is orthogonal to the
       all-ones vector (`∑_v f_S(v) = 0`).
    2. `centered_indicator_norm_sq`: `∑_v f_S(v)^2 = n * |S| * (n - |S|)`.
    3. `centered_indicator_laplacian`: The Laplacian quadratic form satisfies
       `∑_{u, v} A_{u,v} (f_S(u) - f_S(v))^2 = n^2 * cutEdgesOrdered G S`,
       where `cutEdgesOrdered G S = 2 * e(S, S̄)`.
    4. `cheeger_easy_direction`: If the normalized Laplacian spectral gap `λ₂`
       (represented as rational `λ_num / λ_den`) lower-bounds the Rayleigh quotient
       for all nonzero orthogonal integer vectors `f`, then for every cut `S` with
       `0 < |S| ≤ n / 2`, we obtain the exact Cheeger inequality `λ₂ / 2 ≤ h(G)`:
       `λ_num * d * |S| ≤ 2 * λ_den * e(S, S̄)`.
-/

namespace ComplexityTheory.DiscreteCheeger

/-- Sum of an integer function over `Fin n`. -/
def finSumInt {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem foldl_int_shift {Alpha : Type} (l : List Alpha) (f : Alpha → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g := by
  unfold finSumInt
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc x => acc + (f x + g x)) 0 =
      l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => f y + g y), foldl_int_shift xs f, foldl_int_shift xs g, ih]
      omega
  exact aux _

theorem finSumInt_mul_const {n : Nat} (c : Int) (f : Fin n → Int) :
    finSumInt (fun i => c * f i) = c * finSumInt f := by
  unfold finSumInt
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => c * f y), foldl_int_shift xs f, ih, Int.mul_add]
  exact aux _

theorem finSumInt_const {n : Nat} (c : Int) :
    finSumInt (fun _ : Fin n => c) = (n : Int) * c := by
  unfold finSumInt
  have aux : ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + c) 0 = (l.length : Int) * c := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add, List.length_cons]
      rw [foldl_int_shift xs (fun _ => c), ih]
      have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]
  rw [aux, List.length_finRange]

/-- Size of a subset `S : Fin n → Bool` as an integer. -/
def cutCard {n : Nat} (S : Fin n → Bool) : Int :=
  finSumInt (fun v => if S v then 1 else 0)

/-- Centered indicator vector `f_S(v) = if S v then n - |S| else -|S|`. -/
def centeredInd {n : Nat} (S : Fin n → Bool) (v : Fin n) : Int :=
  if S v then (n : Int) - cutCard S else -(cutCard S)

/-- **Orthogonality to Constants**: `∑_v f_S(v) = 0`. -/
theorem centered_indicator_orthog {n : Nat} (S : Fin n → Bool) :
    finSumInt (centeredInd S) = 0 := by
  have hrew : centeredInd S = (fun v => (n : Int) * (if S v then 1 else 0) + (-(cutCard S))) := by
    funext v; unfold centeredInd
    cases S v <;> simp [Int.mul_zero, Int.mul_one]; omega
  rw [hrew, finSumInt_add, finSumInt_mul_const, finSumInt_const]
  change (n : Int) * cutCard S + (n : Int) * -(cutCard S) = 0
  rw [Int.mul_neg]; omega

/-- **Exact L2 Norm Squared**: `∑_v f_S(v)^2 = n * |S| * (n - |S|)`. -/
theorem centered_indicator_norm_sq {n : Nat} (S : Fin n → Bool) :
    finSumInt (fun v => centeredInd S v * centeredInd S v) =
    (n : Int) * cutCard S * ((n : Int) - cutCard S) := by
  let s := cutCard S
  have hpt : (fun v => centeredInd S v * centeredInd S v) =
      (fun v => ((n : Int) * (n : Int) - 2 * (n : Int) * s) * (if S v then 1 else 0) + s * s) := by
    funext v; unfold centeredInd
    cases S v
    · simp [Int.mul_zero, Int.neg_mul_neg, s]
    · simp only [↓reduceIte, Int.mul_one]
      change ((n : Int) - s) * ((n : Int) - s) = (n : Int) * (n : Int) - 2 * (n : Int) * s + s * s
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s (n : Int)]
      have h2 : 2 * (n : Int) * s = (n : Int) * s + (n : Int) * s := by
        rw [Int.mul_assoc 2, Int.two_mul]
      rw [h2]; omega
  rw [hpt, finSumInt_add, finSumInt_mul_const, finSumInt_const]
  change ((n : Int) * (n : Int) - 2 * (n : Int) * s) * s + (n : Int) * (s * s) =
    (n : Int) * s * ((n : Int) - s)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc (n : Int) (n : Int) s,
      Int.mul_assoc (n : Int) s s, Int.mul_right_comm (n : Int) s (n : Int),
      Int.mul_assoc (n : Int) (n : Int) s]
  have h2 : 2 * (n : Int) * s * s = (n : Int) * (s * s) + (n : Int) * (s * s) := by
    rw [Int.mul_assoc (2 * (n : Int)) s s, Int.mul_assoc 2 (n : Int) (s * s), Int.two_mul]
  rw [h2]; omega

/-- A finite simple undirected graph on `Fin n`. -/
structure Graph (n : Nat) where
  adj   : Fin n → Fin n → Bool
  symm  : ∀ u v, adj u v = adj v u
  irref : ∀ u, adj u u = false

/-- Unnormalized Laplacian quadratic form `∑_{u, v} A_{u,v} (f u - f v)^2`. -/
def laplacianQuad {n : Nat} (G : Graph n) (f : Fin n → Int) : Int :=
  finSumInt (fun u => finSumInt (fun v =>
    if G.adj u v then (f u - f v) * (f u - f v) else 0))

/-- Number of ordered edges `(u, v)` crossing the cut `(S, S̄)` (equals `2 * e(S, S̄)`). -/
def cutEdgesOrdered {n : Nat} (G : Graph n) (S : Fin n → Bool) : Int :=
  finSumInt (fun u => finSumInt (fun v =>
    if G.adj u v && (S u != S v) then 1 else 0))

/-- **Laplacian Quadratic Form on Centered Indicator**:
    `∑_{u, v} A_{u,v} (f_S(u) - f_S(v))^2 = n^2 * cutEdgesOrdered G S`. -/
theorem centered_indicator_laplacian {n : Nat} (G : Graph n) (S : Fin n → Bool) :
    laplacianQuad G (centeredInd S) = (n : Int) * (n : Int) * cutEdgesOrdered G S := by
  unfold laplacianQuad cutEdgesOrdered
  rw [← finSumInt_mul_const]
  congr 1; funext u
  rw [← finSumInt_mul_const]
  congr 1; funext v
  unfold centeredInd
  cases hA : G.adj u v
  · simp [Int.mul_zero]
  · cases hSu : S u <;> cases hSv : S v
    · simp [Int.mul_zero]
    · simp only [Bool.true_and, Bool.false_eq_true, show (false != true) = true from rfl, ↓reduceIte, Int.mul_one]
      have hdiff : -(cutCard S) - ((n : Int) - cutCard S) = -(n : Int) := by omega
      rw [hdiff, Int.neg_mul_neg]
    · simp only [Bool.true_and, Bool.false_eq_true, show (true != false) = true from rfl, ↓reduceIte, Int.mul_one]
      have hdiff : ((n : Int) - cutCard S) - -(cutCard S) = (n : Int) := by omega
      rw [hdiff]
    · simp [Int.mul_zero]

/-- **Discrete Cheeger Inequality (Easy / Spectral-to-Expansion Direction, 1984 / 1985)**:
    Suppose `G` is a `d`-regular graph whose second normalized Laplacian eigenvalue
    `λ₂ = λ_num / λ_den` (`λ_den > 0`) satisfies the variational Rayleigh lower bound
      `λ_num * (2 * d * ∑_v f(v)^2) ≤ λ_den * ∑_{u,v} A_{u,v} (f(u) - f(v))^2`
    for every orthogonal integer vector `f` (`∑_v f(v) = 0`).
    Then for every cut `S` with `0 < |S|` and `2 * |S| ≤ n`, letting `e(S, S̄)` be
    the number of undirected cut edges (`2 * e = cutEdgesOrdered G S`), we have:
      `λ_num * d * |S| ≤ 2 * λ_den * e(S, S̄)`
    i.e., `λ₂ / 2 ≤ e(S, S̄) / (d * |S|) = h(S)` (and thus `λ₂ / 2 ≤ h(G)`). -/
theorem cheeger_easy_direction {n : Nat} (G : Graph n) (d lam_num lam_den eCut : Int)
    (hd : 0 ≤ d) (hlam_num : 0 ≤ lam_num) (_hlam_den : 0 < lam_den)
    (hspec : ∀ f : Fin n → Int, finSumInt f = 0 →
      lam_num * (2 * d * finSumInt (fun v => f v * f v)) ≤ lam_den * laplacianQuad G f)
    (S : Fin n → Bool)
    (hpos : 0 < cutCard S) (hhalf : 2 * cutCard S ≤ (n : Int))
    (heCut : cutEdgesOrdered G S = 2 * eCut) :
    lam_num * d * cutCard S ≤ 2 * lam_den * eCut := by
  have hray := hspec (centeredInd S) (centered_indicator_orthog S)
  rw [centered_indicator_norm_sq S, centered_indicator_laplacian G S, heCut] at hray
  have hn_pos : (0 : Int) < (n : Int) := by omega
  have h1 : (n : Int) ≤ 2 * ((n : Int) - cutCard S) := by omega
  have hscale_nn : 0 ≤ lam_num * d * cutCard S * (n : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hlam_num hd) (by omega)) (by omega)
  have hlow : (lam_num * d * cutCard S) * ((n : Int) * (n : Int)) ≤
      lam_num * (2 * d * ((n : Int) * cutCard S * ((n : Int) - cutCard S))) := by
    have hmul := Int.mul_le_mul_of_nonneg_left h1 hscale_nn
    have hlhs : lam_num * d * cutCard S * (n : Int) * (n : Int) =
        (lam_num * d * cutCard S) * ((n : Int) * (n : Int)) := Int.mul_assoc _ _ _
    have hrhs : lam_num * d * cutCard S * (n : Int) * (2 * ((n : Int) - cutCard S)) =
        lam_num * (2 * d * ((n : Int) * cutCard S * ((n : Int) - cutCard S))) := by
      have p1 : d * cutCard S * (n : Int) * (2 * ((n : Int) - cutCard S)) =
          2 * d * ((n : Int) * cutCard S * ((n : Int) - cutCard S)) := by
        rw [← Int.mul_assoc (d * cutCard S * (n : Int)) 2, Int.mul_comm (d * cutCard S * (n : Int)) 2,
            Int.mul_assoc 2, Int.mul_assoc 2 d]
        congr 1
        rw [Int.mul_assoc d (cutCard S) (n : Int), Int.mul_comm (cutCard S) (n : Int),
            Int.mul_assoc d ((n : Int) * cutCard S)]
      rw [Int.mul_assoc lam_num d, Int.mul_assoc lam_num (d * cutCard S),
          Int.mul_assoc lam_num (d * cutCard S * (n : Int)), p1]
    rw [← hlhs, ← hrhs]; exact hmul
  have hcomb : (lam_num * d * cutCard S) * ((n : Int) * (n : Int)) ≤
      (2 * lam_den * eCut) * ((n : Int) * (n : Int)) := by
    have hrhs_eq : lam_den * ((n : Int) * (n : Int) * (2 * eCut)) =
        (2 * lam_den * eCut) * ((n : Int) * (n : Int)) := by
      rw [Int.mul_comm ((n : Int) * (n : Int)) (2 * eCut), ← Int.mul_assoc lam_den (2 * eCut)]
      rw [Int.mul_left_comm lam_den 2 eCut, ← Int.mul_assoc 2 lam_den eCut]
    rw [← hrhs_eq]
    exact Int.le_trans hlow hray
  have hn2_pos : (0 : Int) < (n : Int) * (n : Int) := Int.mul_pos hn_pos hn_pos
  apply Classical.byContradiction
  intro hgt
  have hlt : 2 * lam_den * eCut < lam_num * d * cutCard S := by omega
  have hstrict := Int.mul_lt_mul_of_pos_right hlt hn2_pos
  omega

#print axioms centered_indicator_orthog
#print axioms centered_indicator_norm_sq
#print axioms centered_indicator_laplacian
#print axioms cheeger_easy_direction

end ComplexityTheory.DiscreteCheeger
