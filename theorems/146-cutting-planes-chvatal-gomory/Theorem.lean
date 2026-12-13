/-
  Theorem 146: Cutting Planes Proof System — Chvátal–Gomory Soundness & Poly-Size PHP Refutation
  ==============================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the Cutting Planes (CP) proof system (Cook–Coullard–Turán 1987):
    1. `cp_soundness`: Every Cutting Planes derivation (initial axioms, Boolean
       bounds `0 ≤ x_i ≤ 1`, non-negative linear combinations, and the
       Chvátal–Gomory integer division/ceiling-rounding rule `d | c_i ⊢ ∑(c_i/d)x_i ≥ ⌈b/d⌉`)
       is sound over `{0, 1}^n`.
    2. `cp_refutation_implies_unsat`: Deriving the contradiction `0 ≥ 1` proves
       unsatisfiability over `{0, 1}^n`.
    3. `cp_php_poly_refutation`: Explicit linear-size (`2n + 1` addition steps)
       Cutting Planes refutation of the Pigeonhole Principle `PHP^{n+1}_n`,
       contrasting exponentially with Haken's Resolution lower bound.
-/

namespace ComplexityTheory.CuttingPlanes

/-- Sum of an integer function over `Fin n`. -/
def finSum {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

theorem foldl_int_shift {Alpha : Type} (l : List Alpha) (f : Alpha → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (a + f x), ih (f x), Int.add_assoc]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  unfold finSum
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

theorem finSum_mul_const {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  unfold finSum
  have aux : ∀ (l : List (Fin n)),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_int_shift xs (fun y => c * f y), foldl_int_shift xs f, ih, Int.mul_add]
  exact aux _

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  unfold finSum
  have aux : ∀ (l : List (Fin n)), l.foldl (fun acc _ => acc + (0 : Int)) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
  exact aux _

/-- A linear integer inequality `∑_i coeffs i * x_i ≥ rhs` over `{0, 1}^n`. -/
structure LinIneq (n : Nat) where
  coeffs : Fin n → Int
  rhs    : Int

/-- Boolean variable value as `0` or `1` in `Int`. -/
def bitInt (b : Bool) : Int := if b then 1 else 0

/-- Evaluation of the LHS of a linear inequality at assignment `x : Fin n → Bool`. -/
def LinIneq.evalLHS {n : Nat} (I : LinIneq n) (x : Fin n → Bool) : Int :=
  finSum (fun i => I.coeffs i * bitInt (x i))

/-- Satisfaction of a linear inequality at a `{0, 1}^n` assignment. -/
def LinIneq.holds {n : Nat} (I : LinIneq n) (x : Fin n → Bool) : Prop :=
  I.rhs ≤ I.evalLHS x

/-- Exact ceiling division `⌈b / d⌉` for `d > 0` using Euclidean division. -/
def ceilDiv (b d : Int) : Int :=
  (b + d - 1) / d

/-- Key arithmetic lemma for Chvátal–Gomory rounding:
    if `d > 0` and `b ≤ d * k`, then `⌈b / d⌉ ≤ k`. -/
theorem ceilDiv_le_of_le_mul (b d k : Int) (hd : 0 < d) (h : b ≤ d * k) :
    ceilDiv b d ≤ k := by
  unfold ceilDiv
  have h1 : b + d - 1 < d * (k + 1) := by
    rw [Int.mul_add, Int.mul_one]; omega
  -- By Euclidean division: `b + d - 1 = d * q + r` with `0 ≤ r < d`
  have hrem_nn : 0 ≤ (b + d - 1) % d := Int.emod_nonneg (b + d - 1) (by omega)
  have hdiv : d * ((b + d - 1) / d) + (b + d - 1) % d = b + d - 1 := Int.mul_ediv_add_emod (b + d - 1) d
  have hlt : d * ((b + d - 1) / d) < d * (k + 1) := by omega
  apply Classical.byContradiction
  intro hge
  have hk1 : k + 1 ≤ (b + d - 1) / d := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hk1 (by omega : 0 ≤ d)
  omega

/-- Cutting Planes derivation tree with explicit step-count tracking. -/
inductive CPDerives {n : Nat} (Γ : List (LinIneq n)) : LinIneq n → Nat → Prop where
  | axiom_in {I : LinIneq n} : I ∈ Γ → CPDerives Γ I 1
  | bool_lo (i : Fin n) :
      CPDerives Γ { coeffs := fun j => if j = i then 1 else 0, rhs := 0 } 1
  | bool_hi (i : Fin n) :
      CPDerives Γ { coeffs := fun j => if j = i then -1 else 0, rhs := -1 } 1
  | add {I₁ I₂ : LinIneq n} {s₁ s₂ : Nat} (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      CPDerives Γ I₁ s₁ → CPDerives Γ I₂ s₂ →
      CPDerives Γ
        { coeffs := fun j => a * I₁.coeffs j + b * I₂.coeffs j,
          rhs := a * I₁.rhs + b * I₂.rhs } (s₁ + s₂ + 1)
  | cg_div {I : LinIneq n} {s : Nat} (d : Int) (hd : 0 < d) (q : Fin n → Int)
      (hdiv : ∀ j : Fin n, I.coeffs j = d * q j) :
      CPDerives Γ I s →
      CPDerives Γ { coeffs := q, rhs := ceilDiv I.rhs d } (s + 1)

theorem finSum_single {n : Nat} (i : Fin n) (v : Int) :
    finSum (fun j => if j = i then v else 0) = v := by
  unfold finSum
  have aux : ∀ (l : List (Fin n)), l.Nodup →
      l.foldl (fun acc j => acc + (if j = i then v else 0)) 0 = if i ∈ l then v else 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons, Int.zero_add, List.mem_cons]
      rw [foldl_int_shift rest (fun j => if j = i then v else 0), ih hnd.2]
      by_cases hai : a = i
      · subst hai
        simp only [↓reduceIte, true_or, hnd.1, Int.add_zero]
      · have hia : i ≠ a := Ne.symm hai
        simp only [hai, hia, ↓reduceIte, false_or, Int.zero_add]
  have h := aux (List.finRange n) (List.nodup_finRange n)
  simpa [List.mem_finRange] using h

/-- **Soundness of Cutting Planes (Cook–Coullard–Turán 1987)**:
    Every Cutting Planes derivation (including Chvátal–Gomory division/rounding)
    is sound over `{0, 1}^n`. -/
theorem cp_soundness {n : Nat} {Γ : List (LinIneq n)} {I : LinIneq n} {s : Nat}
    (hder : CPDerives Γ I s) (x : Fin n → Bool) (hΓ : ∀ J ∈ Γ, J.holds x) :
    I.holds x := by
  induction hder with
  | axiom_in hmem => exact hΓ _ hmem
  | bool_lo i =>
    unfold LinIneq.holds LinIneq.evalLHS
    have hrew : (fun j : Fin n => (if j = i then (1 : Int) else 0) * bitInt (x j)) =
        (fun j => if j = i then bitInt (x i) else 0) := by
      funext j; by_cases hji : j = i
      · subst hji; simp [Int.one_mul]
      · simp [hji, Int.zero_mul]
    rw [hrew, finSum_single]
    dsimp only; unfold bitInt; cases x i <;> decide
  | bool_hi i =>
    unfold LinIneq.holds LinIneq.evalLHS
    have hrew : (fun j : Fin n => (if j = i then (-1 : Int) else 0) * bitInt (x j)) =
        (fun j => if j = i then -(bitInt (x i)) else 0) := by
      funext j; by_cases hji : j = i
      · subst hji; simp [Int.neg_mul, Int.one_mul]
      · simp [hji, Int.zero_mul]
    rw [hrew, finSum_single]
    dsimp only; unfold bitInt; cases x i <;> decide
  | @add I₁ I₂ _ _ a b ha hb _ _ ih₁ ih₂ =>
    unfold LinIneq.holds LinIneq.evalLHS at ih₁ ih₂ ⊢
    dsimp only
    have hrew : (fun j => (a * I₁.coeffs j + b * I₂.coeffs j) * bitInt (x j)) =
        (fun j => a * (I₁.coeffs j * bitInt (x j)) + b * (I₂.coeffs j * bitInt (x j))) := by
      funext j; rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    rw [hrew, finSum_add, finSum_mul_const, finSum_mul_const]
    have h1 := Int.mul_le_mul_of_nonneg_left ih₁ ha
    have h2 := Int.mul_le_mul_of_nonneg_left ih₂ hb
    omega
  | @cg_div I₀ _ d hd q hdiv _ ih =>
    unfold LinIneq.holds LinIneq.evalLHS at ih ⊢
    dsimp only
    have hrew : (fun j => I₀.coeffs j * bitInt (x j)) = (fun j => d * (q j * bitInt (x j))) := by
      funext j; rw [hdiv j, Int.mul_assoc]
    rw [hrew, finSum_mul_const] at ih
    exact ceilDiv_le_of_le_mul _ d _ hd ih

/-- Contradiction inequality `0 ≥ 1`. -/
def contradictionIneq (n : Nat) : LinIneq n :=
  { coeffs := fun _ => 0, rhs := 1 }

/-- **Refutation Soundness**: Deriving `0 ≥ 1` in Cutting Planes proves unsatisfiability. -/
theorem cp_refutation_implies_unsat {n : Nat} {Γ : List (LinIneq n)} {s : Nat}
    (href : CPDerives Γ (contradictionIneq n) s) :
    ¬ ∃ x : Fin n → Bool, ∀ J ∈ Γ, J.holds x := by
  rintro ⟨x, hx⟩
  have h := cp_soundness href x hx
  unfold LinIneq.holds LinIneq.evalLHS contradictionIneq at h
  have h0 : (fun j : Fin n => (0 : Int) * bitInt (x j)) = (fun _ => 0) := by
    funext j; simp [Int.zero_mul]
  rw [h0, finSum_zero] at h
  dsimp only at h; omega

/-! ### 2. Polynomial-Size Cutting Planes Refutation of `PHP^{n+1}_n` -/

/-- Variable index encoding `(pigeon i, hole j)` into `Fin ((n + 1) * n)`. -/
def phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) : Fin ((n + 1) * n) :=
  ⟨i.val * n + j.val, by
    have hi := i.isLt; have hj := j.isLt
    have h1 : i.val * n + n ≤ (n + 1) * n := by
      have : i.val + 1 ≤ n + 1 := hi
      calc i.val * n + n = (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (n + 1) * n := Nat.mul_le_mul_right n this
    omega⟩

/-- Pigeon axiom `i`: `∑_j x_{i, j} ≥ 1`. -/
def pigeonIneq (n : Nat) (i : Fin (n + 1)) : LinIneq ((n + 1) * n) :=
  { coeffs := fun v => if v.val / n = i.val then 1 else 0, rhs := 1 }

/-- Hole axiom `j`: `-∑_i x_{i, j} ≥ -1` (at most one pigeon in hole `j`). -/
def holeIneq (n : Nat) (j : Fin n) : LinIneq ((n + 1) * n) :=
  { coeffs := fun v => if v.val % n = j.val then -1 else 0, rhs := -1 }

/-- Complete `PHP^{n+1}_n` linear inequality encoding (`2n + 1` inequalities). -/
def phpAxioms (n : Nat) : List (LinIneq ((n + 1) * n)) :=
  (List.finRange (n + 1)).map (pigeonIneq n) ++ (List.finRange n).map (holeIneq n)

/-- Helper: adding a list of inequalities from `Γ` with coefficient 1 takes `≤ 2 * l.length + 1` steps. -/
theorem cp_sum_list {m : Nat} (Γ : List (LinIneq m)) (l : List (LinIneq m))
    (hl : ∀ I ∈ l, I ∈ Γ) (hne : l ≠ []) :
    ∃ s ≤ 2 * l.length,
      CPDerives Γ
        { coeffs := fun v => l.foldl (fun acc I => acc + I.coeffs v) 0,
          rhs := l.foldl (fun acc I => acc + I.rhs) 0 } s := by
  induction l with
  | nil => exact absurd rfl hne
  | cons I rest ih =>
    cases rest with
    | nil =>
      refine ⟨1, by simp, ?_⟩
      have hmem : I ∈ Γ := hl I List.mem_cons_self
      have heq : ({ coeffs := fun v => [I].foldl (fun acc J => acc + J.coeffs v) 0,
                    rhs := [I].foldl (fun acc J => acc + J.rhs) 0 } : LinIneq m) = I := by
        cases I; simp [List.foldl]
      rw [heq]
      exact CPDerives.axiom_in hmem
    | cons J rest' =>
      obtain ⟨s, hs, hder⟩ := ih (fun K hK => hl K (List.mem_cons_of_mem I hK)) (by simp)
      have hI : CPDerives Γ I 1 := CPDerives.axiom_in (hl I List.mem_cons_self)
      have hadd := CPDerives.add 1 1 (by decide) (by decide) hI hder
      refine ⟨1 + s + 1, by simp only [List.length_cons] at hs ⊢; omega, ?_⟩
      have heq : ({ coeffs := fun v => (1 : Int) * I.coeffs v +
                      1 * (J :: rest').foldl (fun acc K => acc + K.coeffs v) 0,
                    rhs := 1 * I.rhs + 1 * (J :: rest').foldl (fun acc K => acc + K.rhs) 0 } : LinIneq m) =
                  { coeffs := fun v => (I :: J :: rest').foldl (fun acc K => acc + K.coeffs v) 0,
                    rhs := (I :: J :: rest').foldl (fun acc K => acc + K.rhs) 0 } := by
        congr 1
        · funext v
          simp only [List.foldl_cons, Int.zero_add, Int.one_mul]
          rw [foldl_int_shift rest' (fun K => K.coeffs v) (I.coeffs v + J.coeffs v),
              foldl_int_shift rest' (fun K => K.coeffs v) (J.coeffs v), Int.add_assoc]
        · simp only [List.foldl_cons, Int.zero_add, Int.one_mul]
          rw [foldl_int_shift rest' LinIneq.rhs (I.rhs + J.rhs),
              foldl_int_shift rest' LinIneq.rhs J.rhs, Int.add_assoc]
      rw [← heq]
      exact hadd

/-- **Linear-Size Cutting Planes Refutation of `PHP^{n+1}_n` (Cook–Coullard–Turán 1987)**:
    For every `n ≥ 1`, `PHP^{n+1}_n` has a Cutting Planes refutation of size at most
    `4n + 2` (linear in `n`, exponentially shorter than Haken's `2^{\Omega(n)}` Resolution lower bound). -/
theorem cp_php_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ s ≤ 4 * n + 2, CPDerives (phpAxioms n) (contradictionIneq ((n + 1) * n)) s := by
  have hne : phpAxioms n ≠ [] := by
    unfold phpAxioms; simp [List.finRange_succ]
  obtain ⟨s, hs, hder⟩ := cp_sum_list (phpAxioms n) (phpAxioms n) (fun _ h => h) hne
  have hlen : (phpAxioms n).length = 2 * n + 1 := by
    unfold phpAxioms; simp [List.length_finRange]; omega
  refine ⟨s, by omega, ?_⟩
  have hfold_append : ∀ {Alpha : Type} (l₁ l₂ : List Alpha) (f : Alpha → Int),
      (l₁ ++ l₂).foldl (fun acc x => acc + f x) 0 =
      l₁.foldl (fun acc x => acc + f x) 0 + l₂.foldl (fun acc x => acc + f x) 0 := by
    intro Alpha l₁ l₂ f
    rw [List.foldl_append, foldl_int_shift]
  have hsum_const : ∀ {Alpha : Type} (l : List Alpha) (c : Int),
      l.foldl (fun acc _ => acc + c) 0 = (l.length : Int) * c := by
    intro Alpha l c; induction l with
    | nil => simp
    | cons _ rest ih =>
      simp only [List.foldl_cons, Int.zero_add, List.length_cons]
      rw [foldl_int_shift rest (fun _ => c), ih]
      have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]
  have hsum_indicator : ∀ (m : Nat) (target : Nat) (ht : target < m) (c : Int),
      (List.finRange m).foldl (fun acc (i : Fin m) => acc + (if target = i.val then c else 0)) 0 = c := by
    intro m target ht c
    have hrew : (List.finRange m).foldl (fun acc (i : Fin m) => acc + (if target = i.val then c else 0)) 0 =
        finSum (fun i : Fin m => if i = ⟨target, ht⟩ then c else 0) := by
      unfold finSum; congr 1; funext acc i
      by_cases h : i = ⟨target, ht⟩
      · subst h; simp
      · have hne : target ≠ i.val := by
          intro heq; apply h; exact Fin.ext heq.symm
        simp [h, hne]
    rw [hrew, finSum_single]
  have heq : ({ coeffs := fun v => (phpAxioms n).foldl (fun acc I => acc + I.coeffs v) 0,
                rhs := (phpAxioms n).foldl (fun acc I => acc + I.rhs) 0 } : LinIneq ((n + 1) * n)) =
              contradictionIneq ((n + 1) * n) := by
    unfold contradictionIneq phpAxioms
    congr 1
    · funext v
      rw [hfold_append, List.foldl_map, List.foldl_map]
      have hv_lt : v.val < n * (n + 1) := Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm (n + 1) n)
      have hv_div : v.val / n < n + 1 := Nat.div_lt_of_lt_mul hv_lt
      have hv_mod : v.val % n < n := Nat.mod_lt v.val (by omega)
      have h1 := hsum_indicator (n + 1) (v.val / n) hv_div 1
      have h2 := hsum_indicator n (v.val % n) hv_mod (-1)
      change (List.finRange (n + 1)).foldl (fun acc (i : Fin (n + 1)) => acc + (if v.val / n = i.val then (1 : Int) else 0)) 0 +
        (List.finRange n).foldl (fun acc (j : Fin n) => acc + (if v.val % n = j.val then (-1 : Int) else 0)) 0 = 0
      rw [h1, h2]; decide
    · rw [hfold_append, List.foldl_map, List.foldl_map]
      change (List.finRange (n + 1)).foldl (fun acc _ => acc + (1 : Int)) 0 +
        (List.finRange n).foldl (fun acc _ => acc + (-1 : Int)) 0 = 1
      rw [hsum_const, hsum_const, List.length_finRange, List.length_finRange]
      omega
  rw [← heq]
  exact hder

#print axioms cp_soundness
#print axioms cp_refutation_implies_unsat
#print axioms cp_php_poly_refutation

end ComplexityTheory.CuttingPlanes
