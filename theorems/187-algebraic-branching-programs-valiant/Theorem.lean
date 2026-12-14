/-!
# Theorem 187: Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation

## Formalized Results
1. `evalABP_singleEdge`: A 2-vertex ABP with edge label `e` computes `evalLabel e x`.
2. `evalABP_series`: Series composition of two ABPs computes the product of their polynomials.
3. `evalABP_parallel`: Parallel composition of two ABPs computes the sum of their polynomials.
4. `valiant_formula_to_abp_correct`: Every arithmetic formula `φ` over `Int` is exactly
   computed by `formulaToABP φ`.
5. `valiant_formula_to_abp_size`: Valiant's simulation uses at most `formulaSize φ + 1` vertices
   (strictly linear in formula size).
-/

namespace ComplexityTheory.ValiantABP

/-- An arithmetic formula over `n` integer variables with constants, variables, `+`, and `*`. -/
inductive ArithFormula (n : Nat) where
  | const : Int → ArithFormula n
  | var : Fin n → ArithFormula n
  | add : ArithFormula n → ArithFormula n → ArithFormula n
  | mul : ArithFormula n → ArithFormula n → ArithFormula n

/-- Evaluate an arithmetic formula on `x : Fin n → Int`. -/
def evalFormula {n : Nat} : ArithFormula n → (Fin n → Int) → Int
  | ArithFormula.const c, _ => c
  | ArithFormula.var i, x => x i
  | ArithFormula.add f₁ f₂, x => evalFormula f₁ x + evalFormula f₂ x
  | ArithFormula.mul f₁ f₂, x => evalFormula f₁ x * evalFormula f₂ x

/-- Size (number of leaf occurrences) of an arithmetic formula. -/
def formulaSize {n : Nat} : ArithFormula n → Nat
  | ArithFormula.const _ => 1
  | ArithFormula.var _ => 1
  | ArithFormula.add f₁ f₂ => formulaSize f₁ + formulaSize f₂
  | ArithFormula.mul f₁ f₂ => formulaSize f₁ + formulaSize f₂

/-- Integer sum over `Fin m`. -/
def sumFin {m : Nat} (f : Fin m → Int) : Int :=
  (List.finRange m).foldl (fun acc j => acc + f j) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Int) :
    (a :: t).foldl (fun acc x => acc + f x) 0 = f a + t.foldl (fun acc x => acc + f x) 0 := by
  simp only [List.foldl_cons]
  rw [foldl_add_shift]
  omega

private theorem sumFin_congr {m : Nat} (f g : Fin m → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  have hf : f = g := funext h
  rw [hf]

private theorem sumFin_cast {m₁ m₂ : Nat} (h : m₁ = m₂) (f : Fin m₁ → Int) :
    sumFin f = sumFin (fun i : Fin m₂ => f ⟨i.val, by omega⟩) := by
  subst h; rfl

private theorem sumFin_zero {m : Nat} : sumFin (fun _ : Fin m => (0 : Int)) = 0 := by
  unfold sumFin
  have h : ∀ (L : List (Fin m)), L.foldl (fun acc _ => acc + (0 : Int)) 0 = 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih => rw [sumList_cons, ih]; rfl
  exact h (List.finRange m)

private theorem sumFin_add {m : Nat} (f g : Fin m → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  unfold sumFin
  have h : ∀ (L : List (Fin m)),
      L.foldl (fun acc x => acc + (f x + g x)) 0 =
      L.foldl (fun acc x => acc + f x) 0 + L.foldl (fun acc x => acc + g x) 0 := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega
  exact h (List.finRange m)

private theorem sumFin_mul_right {m : Nat} (f : Fin m → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  unfold sumFin
  have h : ∀ (L : List (Fin m)),
      L.foldl (fun acc x => acc + f x * c) 0 = L.foldl (fun acc x => acc + f x) 0 * c := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => rw [sumList_cons, sumList_cons, ih, Int.add_mul]
  exact h (List.finRange m)

private theorem sumFin_single {m : Nat} (k : Fin m) (f : Fin m → Int)
    (h : ∀ i, i ≠ k → f i = 0) : sumFin f = f k := by
  unfold sumFin
  have hmem : k ∈ List.finRange m := List.mem_finRange k
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      (k ∈ L → L.foldl (fun acc x => acc + f x) 0 = f k) ∧
      (k ∉ L → L.foldl (fun acc x => acc + f x) 0 = 0) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨fun hm => by simp at hm, fun _ => rfl⟩
    | cons a t ih =>
      intro hndL
      simp only [List.nodup_cons] at hndL
      obtain ⟨ihm, ihnm⟩ := ih hndL.2
      constructor
      · intro hka
        rw [sumList_cons]
        simp only [List.mem_cons] at hka
        rcases hka with rfl | hkt
        · rw [ihnm hndL.1, Int.add_zero]
        · have hne : a ≠ k := fun heq => hndL.1 (heq ▸ hkt)
          rw [h a hne, Int.zero_add, ihm hkt]
      · intro hka
        rw [sumList_cons]
        have hne : a ≠ k := fun heq => hka (heq ▸ List.mem_cons_self ..)
        have hnt : k ∉ t := fun hkt => hka (List.mem_cons_of_mem a hkt)
        rw [h a hne, ihnm hnt, Int.zero_add]
  exact (hgen (List.finRange m) hnd).1 hmem

private theorem sumFin_succ_last {k : Nat} (g : Fin (k + 1) → Int) :
    sumFin g = sumFin (fun i : Fin k => g ⟨i.val, by omega⟩) + g ⟨k, Nat.lt_succ_self k⟩ := by
  unfold sumFin
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hmap : ∀ (L : List (Fin k)),
      (L.map Fin.castSucc).foldl (fun acc x => acc + g x) 0 =
      L.foldl (fun acc x => acc + g ⟨x.val, by omega⟩) 0 := by
    intro L
    induction L with
    | nil => rfl
    | cons a t iht => rw [List.map_cons, sumList_cons, sumList_cons, iht]; rfl
  rw [hmap]
  rfl

private theorem sumFin_split_nat (m₁ m₂ : Nat) (f : Fin (m₁ + m₂) → Int) :
    sumFin f =
      sumFin (fun i : Fin m₁ => f ⟨i.val, by omega⟩) +
      sumFin (fun j : Fin m₂ => f ⟨m₁ + j.val, by omega⟩) := by
  induction m₂ with
  | zero =>
    have h0 : sumFin (fun j : Fin 0 => f ⟨m₁ + j.val, by omega⟩) = 0 := rfl
    rw [h0, Int.add_zero]
    rfl
  | succ m₂ ih =>
    rw [sumFin_cast (show m₁ + (m₂ + 1) = (m₁ + m₂) + 1 by omega) f]
    rw [sumFin_succ_last, sumFin_succ_last (fun j : Fin (m₂ + 1) => f ⟨m₁ + j.val, by omega⟩)]
    rw [ih (fun i : Fin (m₁ + m₂) => f ⟨i.val, by omega⟩)]
    dsimp only
    omega

/-- An affine-linear edge label `const + ∑_i coeff i * x i` on an ABP edge. -/
structure EdgeLabel (n : Nat) where
  const : Int
  coeff : Fin n → Int

/-- Evaluate an affine-linear edge label on `x : Fin n → Int`. -/
def evalLabel {n : Nat} (e : EdgeLabel n) (x : Fin n → Int) : Int :=
  e.const + sumFin (fun i => e.coeff i * x i)

def EdgeLabel.zero {n : Nat} : EdgeLabel n := ⟨0, fun _ => 0⟩
def EdgeLabel.ofConst {n : Nat} (c : Int) : EdgeLabel n := ⟨c, fun _ => 0⟩
def EdgeLabel.ofVar {n : Nat} (i : Fin n) : EdgeLabel n :=
  ⟨0, fun j => if j = i then 1 else 0⟩
def EdgeLabel.add {n : Nat} (e₁ e₂ : EdgeLabel n) : EdgeLabel n :=
  ⟨e₁.const + e₂.const, fun i => e₁.coeff i + e₂.coeff i⟩

theorem evalLabel_zero {n : Nat} (x : Fin n → Int) : evalLabel (EdgeLabel.zero (n := n)) x = 0 := by
  unfold evalLabel EdgeLabel.zero
  have : (fun i : Fin n => (0 : Int) * x i) = fun _ => 0 := funext (fun _ => Int.zero_mul _)
  rw [this, sumFin_zero]; rfl

theorem evalLabel_ofConst {n : Nat} (c : Int) (x : Fin n → Int) :
    evalLabel (EdgeLabel.ofConst (n := n) c) x = c := by
  unfold evalLabel EdgeLabel.ofConst
  have : (fun i : Fin n => (0 : Int) * x i) = fun _ => 0 := funext (fun _ => Int.zero_mul _)
  rw [this, sumFin_zero, Int.add_zero]

theorem evalLabel_ofVar {n : Nat} (i : Fin n) (x : Fin n → Int) :
    evalLabel (EdgeLabel.ofVar i) x = x i := by
  unfold evalLabel EdgeLabel.ofVar
  rw [Int.zero_add]
  have hsingle := sumFin_single i (fun j => (if j = i then (1 : Int) else 0) * x j) (fun j hne => by
    simp [hne])
  simpa using hsingle

theorem evalLabel_add {n : Nat} (e₁ e₂ : EdgeLabel n) (x : Fin n → Int) :
    evalLabel (EdgeLabel.add e₁ e₂) x = evalLabel e₁ x + evalLabel e₂ x := by
  unfold evalLabel EdgeLabel.add
  dsimp only
  have hdist : (fun i => (e₁.coeff i + e₂.coeff i) * x i) =
      fun i => e₁.coeff i * x i + e₂.coeff i * x i :=
    funext (fun i => Int.add_mul _ _ _)
  rw [hdist, sumFin_add]
  omega

/-- An Algebraic Branching Program (ABP) on `internal + 2` vertices `{0, ..., internal + 1}`
    with source `0`, sink `internal + 1`, and strictly forward edges `u < v`. -/
structure ABP (n : Nat) where
  internal : Nat
  edge : Fin (internal + 2) → Fin (internal + 2) → EdgeLabel n

/-- Total vertex count of an ABP (`internal + 2`). -/
def ABP.numVerts {n : Nat} (A : ABP n) : Nat := A.internal + 2

/-- Sum of weights of all directed paths from vertex `u` to the sink `A.internal + 1`. -/
def evalFrom {n : Nat} (A : ABP n) (x : Fin n → Int) (u : Nat) (hu : u < A.internal + 2) : Int :=
  if _h : u = A.internal + 1 then 1
  else
    sumFin (fun v : Fin (A.internal + 2) =>
      if _hv : u < v.val then
        evalLabel (A.edge ⟨u, hu⟩ v) x * evalFrom A x v.val v.isLt
      else 0)
termination_by A.internal + 1 - u
decreasing_by omega

/-- Polynomial computed by an ABP (sum of all source-to-sink path weights). -/
def evalABP {n : Nat} (A : ABP n) (x : Fin n → Int) : Int :=
  evalFrom A x 0 (Nat.zero_lt_succ _)

/-- Single-edge 2-vertex ABP computing `e`. -/
def singleEdge {n : Nat} (e : EdgeLabel n) : ABP n where
  internal := 0
  edge := fun u v => if u.val = 0 ∧ v.val = 1 then e else EdgeLabel.zero

/-- **Theorem 187a (Single-Edge ABP)**: `evalABP (singleEdge e) x = evalLabel e x`. -/
theorem evalABP_singleEdge {n : Nat} (e : EdgeLabel n) (x : Fin n → Int) :
    evalABP (singleEdge e) x = evalLabel e x := by
  unfold evalABP
  rw [evalFrom]
  have hne01 : ¬(0 = (singleEdge e).internal + 1) := by simp [singleEdge]
  simp only [hne01, dite_false]
  have hsingle := sumFin_single (⟨1, by simp [singleEdge]⟩ : Fin ((singleEdge e).internal + 2))
    (fun v : Fin ((singleEdge e).internal + 2) =>
      if _hv : 0 < v.val then
        evalLabel ((singleEdge e).edge ⟨0, Nat.zero_lt_succ _⟩ v) x *
          evalFrom (singleEdge e) x v.val v.isLt
      else 0)
    (fun v hne => by
      have hv0 : v.val = 0 := by
        have := v.isLt
        simp [singleEdge] at this
        have : v.val ≠ 1 := fun h => hne (Fin.ext h)
        omega
      simp [hv0])
  rw [hsingle]
  have h1 : evalFrom (singleEdge e) x 1 (by simp [singleEdge]) = 1 := by
    rw [evalFrom]; simp [singleEdge]
  simp only [show (0 : Nat) < 1 by omega, dite_true, h1, Int.mul_one]
  rfl

/-- Series composition of `A` and `B`: identifies sink of `A` (`A.internal + 1`) with source of `B`. -/
def series {n : Nat} (A B : ABP n) : ABP n where
  internal := A.internal + 1 + B.internal
  edge := fun u v =>
    if _hu : u.val ≤ A.internal + 1 then
      if _hv : v.val ≤ A.internal + 1 then
        A.edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      else if _hu_eq : u.val = A.internal + 1 then
        B.edge ⟨0, by omega⟩ ⟨v.val - (A.internal + 1), by omega⟩
      else EdgeLabel.zero
    else
      if _hv : A.internal + 1 ≤ v.val then
        B.edge ⟨u.val - (A.internal + 1), by omega⟩ ⟨v.val - (A.internal + 1), by omega⟩
      else EdgeLabel.zero

private theorem evalFrom_series_right {n : Nat} (A B : ABP n) (x : Fin n → Int)
    (u : Nat) (hu : u < (series A B).internal + 2) (hge : A.internal + 1 ≤ u) :
    evalFrom (series A B) x u hu = evalFrom B x (u - (A.internal + 1)) (by simp [series] at hu; omega) := by
  rw [evalFrom, evalFrom]
  have hEq : (u = (series A B).internal + 1) ↔ (u - (A.internal + 1) = B.internal + 1) := by
    simp only [series]; omega
  by_cases htop : u = (series A B).internal + 1
  · have htop' : u - (A.internal + 1) = B.internal + 1 := hEq.mp htop
    simp only [htop', dite_true]
    simp only [htop, dite_true]
  · have htop' : u - (A.internal + 1) ≠ B.internal + 1 := fun h => htop (hEq.mpr h)
    simp only [htop', dite_false]
    simp only [htop, dite_false]
    rw [sumFin_cast (show (series A B).internal + 2 = (A.internal + 1) + (B.internal + 2) by simp [series]; omega)]
    rw [sumFin_split_nat (A.internal + 1) (B.internal + 2)]
    have hleft0 : sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : u < i.val then
          evalLabel ((series A B).edge ⟨u, hu⟩ ⟨i.val, by simp [series]; omega⟩) x *
            evalFrom (series A B) x i.val (by simp [series]; omega)
        else 0) = 0 := by
      have : (fun i : Fin (A.internal + 1) =>
          if _hv : u < i.val then
            evalLabel ((series A B).edge ⟨u, hu⟩ ⟨i.val, by simp [series]; omega⟩) x *
              evalFrom (series A B) x i.val (by simp [series]; omega)
          else 0) = fun _ => 0 := by
        funext i
        have hlt : ¬(u < i.val) := by have := i.isLt; omega
        simp [hlt]
      rw [this, sumFin_zero]
    rw [hleft0, Int.zero_add]
    apply sumFin_congr
    intro j
    by_cases hv : u < A.internal + 1 + j.val
    · have hv' : u - (A.internal + 1) < j.val := by omega
      simp only [hv, hv', dite_true]
      have hrec := evalFrom_series_right A B x (A.internal + 1 + j.val) (by simp [series]; omega) (by omega)
      have hsub : A.internal + 1 + j.val - (A.internal + 1) = j.val := by omega
      have hedge : (series A B).edge ⟨u, hu⟩ ⟨A.internal + 1 + j.val, by simp [series]; omega⟩ =
          B.edge ⟨u - (A.internal + 1), by simp [series] at hu; omega⟩ j := by
        dsimp only [series]
        by_cases hu_eq : u = A.internal + 1
        · have hv_nle : ¬(A.internal + 1 + j.val ≤ A.internal + 1) := by omega
          simp only [hv_nle, hu_eq, Nat.le_refl, dite_true, dite_false]
          have hf1 : (⟨0, by omega⟩ : Fin (B.internal + 2)) = ⟨A.internal + 1 - (A.internal + 1), by omega⟩ :=
            Fin.ext (show 0 = A.internal + 1 - (A.internal + 1) by omega)
          have hf2 : (⟨A.internal + 1 + j.val - (A.internal + 1), by omega⟩ : Fin (B.internal + 2)) = j :=
            Fin.ext (show A.internal + 1 + j.val - (A.internal + 1) = j.val by omega)
          have hcongr : ∀ (x₁ x₂ y₁ y₂ : Fin (B.internal + 2)), x₁ = x₂ → y₁ = y₂ → B.edge x₁ y₁ = B.edge x₂ y₂ := by
            rintro _ _ _ _ rfl rfl; rfl
          exact hcongr _ _ _ _ hf1 hf2
        · have hu_nle : ¬(u ≤ A.internal + 1) := by omega
          have hv_ge : A.internal + 1 ≤ A.internal + 1 + j.val := by omega
          simp only [hu_nle, hv_ge, dite_false, dite_true]
          have hf2 : (⟨A.internal + 1 + j.val - (A.internal + 1), by omega⟩ : Fin (B.internal + 2)) = j :=
            Fin.ext (by omega)
          exact congrArg (B.edge _) hf2
      rw [hedge, hrec]
      congr 1
      simp [hsub]
    · have hv' : ¬(u - (A.internal + 1) < j.val) := by omega
      simp [hv, hv']
termination_by (series A B).internal + 1 - u
decreasing_by omega

private theorem evalFrom_series_left {n : Nat} (A B : ABP n) (x : Fin n → Int)
    (u : Nat) (hu : u < A.internal + 2) :
    evalFrom (series A B) x u (by simp [series]; omega) = evalFrom A x u hu * evalABP B x := by
  by_cases htop : u = A.internal + 1
  · have hA1 : evalFrom A x u hu = 1 := by rw [evalFrom]; simp [htop]
    rw [hA1, Int.one_mul]
    have hR := evalFrom_series_right A B x u (by simp [series]; omega) (by omega)
    have hsub : u - (A.internal + 1) = 0 := by omega
    simpa [evalABP, hsub] using hR
  · rw [evalFrom, evalFrom]
    have htop' : u ≠ (series A B).internal + 1 := by simp [series]; omega
    simp only [htop', htop, dite_false]
    rw [sumFin_cast (show (series A B).internal + 2 = (A.internal + 2) + (B.internal + 1) by simp [series]; omega)]
    rw [sumFin_split_nat (A.internal + 2) (B.internal + 1)]
    have hright0 : sumFin (fun j : Fin (B.internal + 1) =>
        if _hv : u < A.internal + 2 + j.val then
          evalLabel ((series A B).edge ⟨u, by simp [series]; omega⟩ ⟨A.internal + 2 + j.val, by simp [series]; omega⟩) x *
            evalFrom (series A B) x (A.internal + 2 + j.val) (by simp [series]; omega)
        else 0) = 0 := by
      have : (fun j : Fin (B.internal + 1) =>
          if _hv : u < A.internal + 2 + j.val then
            evalLabel ((series A B).edge ⟨u, by simp [series]; omega⟩ ⟨A.internal + 2 + j.val, by simp [series]; omega⟩) x *
              evalFrom (series A B) x (A.internal + 2 + j.val) (by simp [series]; omega)
          else 0) = fun _ => 0 := by
        funext j
        have hv : u < A.internal + 2 + j.val := by omega
        have hedge : (series A B).edge ⟨u, by simp [series]; omega⟩ ⟨A.internal + 2 + j.val, by simp [series]; omega⟩ =
            EdgeLabel.zero := by
          dsimp only [series]
          have h1 : u ≤ A.internal + 1 := by omega
          have h2 : ¬(A.internal + 2 + j.val ≤ A.internal + 1) := by omega
          simp only [h1, h2, htop, dite_true, dite_false]
        simp [hv, hedge, evalLabel_zero]
      rw [this, sumFin_zero]
    rw [hright0, Int.add_zero, ← sumFin_mul_right]
    apply sumFin_congr
    intro v
    by_cases hv : u < v.val
    · simp only [hv, dite_true]
      have hedge : (series A B).edge ⟨u, by simp [series]; omega⟩ ⟨v.val, by simp [series]; omega⟩ =
          A.edge ⟨u, hu⟩ v := by
        dsimp only [series]
        have h1 : u ≤ A.internal + 1 := by omega
        have h2 : v.val ≤ A.internal + 1 := by omega
        simp only [h1, h2, dite_true]
      have hrec := evalFrom_series_left A B x v.val v.isLt
      rw [hedge, hrec, Int.mul_assoc]
    · simp [hv]
termination_by A.internal + 1 - u
decreasing_by omega

/-- **Theorem 187b (Series Composition Computes Product)**:
    `evalABP (series A B) x = evalABP A x * evalABP B x`. -/
theorem evalABP_series {n : Nat} (A B : ABP n) (x : Fin n → Int) :
    evalABP (series A B) x = evalABP A x * evalABP B x :=
  evalFrom_series_left A B x 0 (Nat.zero_lt_succ _)

/-- Parallel composition of `A` and `B`: identifies source `0` and sink `A.internal + B.internal + 1`. -/
def parallel {n : Nat} (A B : ABP n) : ABP n where
  internal := A.internal + B.internal
  edge := fun u v =>
    let sink := A.internal + B.internal + 1
    if _hu0 : u.val = 0 then
      if _hv_sink : v.val = sink then
        EdgeLabel.add
          (A.edge ⟨0, by omega⟩ ⟨A.internal + 1, by omega⟩)
          (B.edge ⟨0, by omega⟩ ⟨B.internal + 1, by omega⟩)
      else if _hvA : v.val ≤ A.internal then
        A.edge ⟨0, by omega⟩ ⟨v.val, by omega⟩
      else
        B.edge ⟨0, by omega⟩ ⟨v.val - A.internal, by omega⟩
    else if _huA : u.val ≤ A.internal then
      if _hv_sink : v.val = sink then
        A.edge ⟨u.val, by omega⟩ ⟨A.internal + 1, by omega⟩
      else if _hvA : v.val ≤ A.internal then
        A.edge ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
      else EdgeLabel.zero
    else if _huB : u.val ≤ A.internal + B.internal then
      if _hv_sink : v.val = sink then
        B.edge ⟨u.val - A.internal, by omega⟩ ⟨B.internal + 1, by omega⟩
      else if _hvB : A.internal < v.val then
        B.edge ⟨u.val - A.internal, by omega⟩ ⟨v.val - A.internal, by omega⟩
      else EdgeLabel.zero
    else EdgeLabel.zero

private theorem evalFrom_parallel_B {n : Nat} (A B : ABP n) (x : Fin n → Int)
    (u : Nat) (hu : u < (parallel A B).internal + 2) (hgt : A.internal < u) :
    evalFrom (parallel A B) x u hu = evalFrom B x (u - A.internal) (by simp [parallel] at hu; omega) := by
  rw [evalFrom, evalFrom]
  have hEq : (u = (parallel A B).internal + 1) ↔ (u - A.internal = B.internal + 1) := by
    simp only [parallel]; omega
  by_cases htop : u = (parallel A B).internal + 1
  · have htop' : u - A.internal = B.internal + 1 := hEq.mp htop
    simp only [htop', dite_true]
    simp only [htop, dite_true]
  · have htop' : u - A.internal ≠ B.internal + 1 := fun h => htop (hEq.mpr h)
    simp only [htop', dite_false]
    simp only [htop, dite_false]
    rw [sumFin_cast (show (parallel A B).internal + 2 = (A.internal + 1) + (B.internal + 1) by simp [parallel]; omega)]
    rw [sumFin_split_nat (A.internal + 1) (B.internal + 1)]
    have hleft0 : sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : u < i.val then
          evalLabel ((parallel A B).edge ⟨u, hu⟩ ⟨i.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x i.val (by simp [parallel]; omega)
        else 0) = 0 := by
      have : (fun i : Fin (A.internal + 1) =>
          if _hv : u < i.val then
            evalLabel ((parallel A B).edge ⟨u, hu⟩ ⟨i.val, by simp [parallel]; omega⟩) x *
              evalFrom (parallel A B) x i.val (by simp [parallel]; omega)
          else 0) = fun _ => 0 := by
        funext i
        have hlt : ¬(u < i.val) := by have := i.isLt; omega
        simp [hlt]
      rw [this, sumFin_zero]
    rw [hleft0, Int.zero_add]
    rw [sumFin_cast (show B.internal + 2 = 1 + (B.internal + 1) by omega)]
    rw [sumFin_split_nat 1 (B.internal + 1)]
    have hB0 : sumFin (fun i : Fin 1 =>
        if _hv : u - A.internal < i.val then
          evalLabel (B.edge ⟨u - A.internal, by simp [parallel] at hu; omega⟩ ⟨i.val, by omega⟩) x *
            evalFrom B x i.val (by omega)
        else 0) = 0 := by
      have : (fun i : Fin 1 =>
          if _hv : u - A.internal < i.val then
            evalLabel (B.edge ⟨u - A.internal, by simp [parallel] at hu; omega⟩ ⟨i.val, by omega⟩) x *
              evalFrom B x i.val (by omega)
          else 0) = fun _ => 0 := by
        funext i; simp
      rw [this, sumFin_zero]
    rw [hB0, Int.zero_add]
    apply sumFin_congr
    intro j
    by_cases hv : u < A.internal + 1 + j.val
    · have hv' : u - A.internal < 1 + j.val := by omega
      simp only [hv, hv', dite_true]
      have hrec := evalFrom_parallel_B A B x (A.internal + 1 + j.val) (by simp [parallel]; omega) (by omega)
      have hsub : A.internal + 1 + j.val - A.internal = 1 + j.val := by omega
      have hedge : (parallel A B).edge ⟨u, hu⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩ =
          B.edge ⟨u - A.internal, by simp [parallel] at hu; omega⟩ ⟨1 + j.val, by omega⟩ := by
        dsimp only [parallel]
        have hu0 : ¬(u = 0) := by omega
        have huA : ¬(u ≤ A.internal) := by omega
        have huB : u ≤ A.internal + B.internal := by simp [parallel] at htop hu; omega
        simp only [hu0, huA, huB, dite_false, dite_true]
        by_cases hvs : A.internal + 1 + j.val = A.internal + B.internal + 1
        · simp only [hvs, dite_true]
          exact congrArg (B.edge _) (Fin.ext (show B.internal + 1 = 1 + j.val by omega))
        · have hvB : A.internal < A.internal + 1 + j.val := by omega
          simp only [hvs, hvB, dite_false, dite_true]
          exact congrArg (B.edge _) (Fin.ext (show A.internal + 1 + j.val - A.internal = 1 + j.val by omega))
      rw [hedge, hrec]
      congr 1
      simp [hsub]
    · have hv' : ¬(u - A.internal < 1 + j.val) := by omega
      simp [hv, hv']
termination_by (parallel A B).internal + 1 - u
decreasing_by omega

private theorem evalFrom_parallel_A {n : Nat} (A B : ABP n) (x : Fin n → Int)
    (u : Nat) (hu : u < A.internal + 1) (hpos : 0 < u) :
    evalFrom (parallel A B) x u (by simp [parallel]; omega) = evalFrom A x u (by omega) := by
  rw [evalFrom, evalFrom]
  have htopP : u ≠ (parallel A B).internal + 1 := by simp [parallel]; omega
  have htopA : u ≠ A.internal + 1 := by omega
  simp only [htopP, htopA, dite_false]
  rw [sumFin_cast (show (parallel A B).internal + 2 = (A.internal + 1) + (B.internal + 1) by simp [parallel]; omega)]
  rw [sumFin_split_nat (A.internal + 1) (B.internal + 1)]
  rw [sumFin_split_nat (A.internal + 1) 1]
  have hleft :
      sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : u < i.val then
          evalLabel ((parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨i.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x i.val (by simp [parallel]; omega)
        else 0) =
      sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : u < i.val then
          evalLabel (A.edge ⟨u, by omega⟩ ⟨i.val, by omega⟩) x * evalFrom A x i.val (by omega)
        else 0) := by
    apply sumFin_congr
    intro i
    by_cases hv : u < i.val
    · simp only [hv, dite_true]
      have hedge : (parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨i.val, by simp [parallel]; omega⟩ =
          A.edge ⟨u, by omega⟩ ⟨i.val, by omega⟩ := by
        dsimp only [parallel]
        have hu0 : ¬(u = 0) := by omega
        have huA : u ≤ A.internal := by omega
        have hvs : ¬(i.val = A.internal + B.internal + 1) := by have := i.isLt; omega
        have hvA : i.val ≤ A.internal := by have := i.isLt; omega
        simp only [hu0, huA, hvs, hvA, dite_false, dite_true]
      have hrec := evalFrom_parallel_A A B x i.val i.isLt (by omega)
      rw [hedge, hrec]
    · simp [hv]
  have hright :
      sumFin (fun j : Fin (B.internal + 1) =>
        if _hv : u < A.internal + 1 + j.val then
          evalLabel ((parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x (A.internal + 1 + j.val) (by simp [parallel]; omega)
        else 0) =
      sumFin (fun j : Fin 1 =>
        if _hv : u < A.internal + 1 + j.val then
          evalLabel (A.edge ⟨u, by omega⟩ ⟨A.internal + 1 + j.val, by omega⟩) x *
            evalFrom A x (A.internal + 1 + j.val) (by omega)
        else 0) := by
    have hL := sumFin_single (⟨B.internal, Nat.lt_succ_self _⟩ : Fin (B.internal + 1))
      (fun j : Fin (B.internal + 1) =>
        if _hv : u < A.internal + 1 + j.val then
          evalLabel ((parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x (A.internal + 1 + j.val) (by simp [parallel]; omega)
        else 0)
      (fun j hne => by
        have hj : j.val ≠ B.internal := fun h => hne (Fin.ext h)
        have hvs : ¬(A.internal + 1 + j.val = A.internal + B.internal + 1) := by omega
        have hvA : ¬(A.internal + 1 + j.val ≤ A.internal) := by omega
        have hu0 : ¬(u = 0) := by omega
        have huA : u ≤ A.internal := by omega
        have hedge : (parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩ =
            EdgeLabel.zero := by
          dsimp only [parallel]; simp only [hu0, huA, hvs, hvA, dite_false, dite_true]
        simp [hedge, evalLabel_zero])
    have hR := sumFin_single (⟨0, Nat.zero_lt_one⟩ : Fin 1)
      (fun j : Fin 1 =>
        if _hv : u < A.internal + 1 + j.val then
          evalLabel (A.edge ⟨u, by omega⟩ ⟨A.internal + 1 + j.val, by omega⟩) x *
            evalFrom A x (A.internal + 1 + j.val) (by omega)
        else 0)
      (fun j hne => absurd (Fin.ext (by have := j.isLt; omega)) hne)
    rw [hL, hR]
    have hv1 : u < A.internal + 1 + B.internal := by omega
    have hv2 : u < A.internal + 1 + 0 := by omega
    simp only [hv1, hv2, dite_true]
    have hsinkP : evalFrom (parallel A B) x (A.internal + 1 + B.internal) (by simp [parallel]; omega) = 1 := by
      rw [evalFrom]; simp [parallel]; omega
    have hsinkA : evalFrom A x (A.internal + 1 + 0) (by omega) = 1 := by
      rw [evalFrom]; simp
    have hedge : (parallel A B).edge ⟨u, by simp [parallel]; omega⟩ ⟨A.internal + 1 + B.internal, by simp [parallel]; omega⟩ =
        A.edge ⟨u, by omega⟩ ⟨A.internal + 1 + 0, by omega⟩ := by
      dsimp only [parallel]
      have hu0 : ¬(u = 0) := by omega
      have huA : u ≤ A.internal := by omega
      have hvs : A.internal + 1 + B.internal = A.internal + B.internal + 1 := by omega
      simp only [hu0, huA, hvs, dite_false, dite_true]
    rw [hedge, hsinkP, hsinkA]
  rw [hleft, hright]
termination_by A.internal + 1 - u
decreasing_by omega

/-- **Theorem 187c (Parallel Composition Computes Sum)**:
    `evalABP (parallel A B) x = evalABP A x + evalABP B x`. -/
theorem evalABP_parallel {n : Nat} (A B : ABP n) (x : Fin n → Int) :
    evalABP (parallel A B) x = evalABP A x + evalABP B x := by
  unfold evalABP
  rw [evalFrom, evalFrom, evalFrom]
  have hnP : ¬(0 = (parallel A B).internal + 1) := by simp [parallel]
  have hnA : ¬(0 = A.internal + 1) := by omega
  have hnB : ¬(0 = B.internal + 1) := by omega
  simp only [hnP, hnA, hnB, dite_false]
  rw [sumFin_cast (show (parallel A B).internal + 2 = (A.internal + 1) + (B.internal + 1) by simp [parallel]; omega)]
  rw [sumFin_split_nat (A.internal + 1) (B.internal + 1)]
  rw [sumFin_split_nat B.internal 1]
  rw [sumFin_split_nat (A.internal + 1) 1]
  rw [sumFin_cast (show B.internal + 2 = 1 + (B.internal + 1) by omega)]
  rw [sumFin_split_nat 1 (B.internal + 1), sumFin_split_nat B.internal 1]
  have hB0 : sumFin (fun i : Fin 1 =>
      if _hv : 0 < i.val then
        evalLabel (B.edge ⟨0, by omega⟩ ⟨i.val, by omega⟩) x * evalFrom B x i.val (by omega)
      else 0) = 0 := by
    have : (fun i : Fin 1 =>
        if _hv : 0 < i.val then
          evalLabel (B.edge ⟨0, by omega⟩ ⟨i.val, by omega⟩) x * evalFrom B x i.val (by omega)
        else 0) = fun _ => 0 := by
      funext i; simp
    rw [this, sumFin_zero]
  rw [hB0, Int.zero_add]
  have hpartA :
      sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : 0 < i.val then
          evalLabel ((parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨i.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x i.val (by simp [parallel]; omega)
        else 0) =
      sumFin (fun i : Fin (A.internal + 1) =>
        if _hv : 0 < i.val then
          evalLabel (A.edge ⟨0, by omega⟩ ⟨i.val, by omega⟩) x * evalFrom A x i.val (by omega)
        else 0) := by
    apply sumFin_congr; intro i
    by_cases hv : 0 < i.val
    · simp only [hv, dite_true]
      have hedge : (parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨i.val, by simp [parallel]; omega⟩ =
          A.edge ⟨0, by omega⟩ ⟨i.val, by omega⟩ := by
        dsimp only [parallel]
        have hvs : ¬(i.val = A.internal + B.internal + 1) := by have := i.isLt; omega
        have hvA : i.val ≤ A.internal := by have := i.isLt; omega
        simp only [hvs, hvA, dite_true, dite_false]
      rw [hedge, evalFrom_parallel_A A B x i.val i.isLt hv]
    · simp [hv]
  have hpartB :
      sumFin (fun j : Fin B.internal =>
        if _hv : 0 < A.internal + 1 + j.val then
          evalLabel ((parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x (A.internal + 1 + j.val) (by simp [parallel]; omega)
        else 0) =
      sumFin (fun j : Fin B.internal =>
        if _hv : 0 < 1 + j.val then
          evalLabel (B.edge ⟨0, by omega⟩ ⟨1 + j.val, by omega⟩) x * evalFrom B x (1 + j.val) (by omega)
        else 0) := by
    apply sumFin_congr; intro j
    have hv1 : 0 < A.internal + 1 + j.val := by omega
    have hv2 : 0 < 1 + j.val := by omega
    simp only [hv1, hv2, dite_true]
    have hedge : (parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨A.internal + 1 + j.val, by simp [parallel]; omega⟩ =
        B.edge ⟨0, by omega⟩ ⟨1 + j.val, by omega⟩ := by
      dsimp only [parallel]
      have hvs : ¬(A.internal + 1 + j.val = A.internal + B.internal + 1) := by have := j.isLt; omega
      have hvA : ¬(A.internal + 1 + j.val ≤ A.internal) := by omega
      simp only [hvs, hvA, dite_true, dite_false]
      exact congrArg (B.edge _) (Fin.ext (show A.internal + 1 + j.val - A.internal = 1 + j.val by omega))
    have hrec := evalFrom_parallel_B A B x (A.internal + 1 + j.val) (by simp [parallel]; omega) (by omega)
    have hsub : A.internal + 1 + j.val - A.internal = 1 + j.val := by omega
    rw [hedge, hrec]
    congr 1
    simp [hsub]
  have hpartSink :
      sumFin (fun j : Fin 1 =>
        if _hv : 0 < A.internal + 1 + (B.internal + j.val) then
          evalLabel ((parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨A.internal + 1 + (B.internal + j.val), by simp [parallel]; omega⟩) x *
            evalFrom (parallel A B) x (A.internal + 1 + (B.internal + j.val)) (by simp [parallel]; omega)
        else 0) =
      sumFin (fun j : Fin 1 =>
        if _hv : 0 < A.internal + 1 + j.val then
          evalLabel (A.edge ⟨0, by omega⟩ ⟨A.internal + 1 + j.val, by omega⟩) x *
            evalFrom A x (A.internal + 1 + j.val) (by omega)
        else 0) +
      sumFin (fun j : Fin 1 =>
        if _hv : 0 < 1 + (B.internal + j.val) then
          evalLabel (B.edge ⟨0, by omega⟩ ⟨1 + (B.internal + j.val), by omega⟩) x *
            evalFrom B x (1 + (B.internal + j.val)) (by omega)
        else 0) := by
    rw [← sumFin_add]
    apply sumFin_congr; intro j
    have hj0 : j.val = 0 := by have := j.isLt; omega
    simp only [hj0, Nat.add_zero]
    have hv1 : 0 < A.internal + 1 + B.internal := by omega
    have hv2 : 0 < A.internal + 1 := by omega
    have hv3 : 0 < 1 + B.internal := by omega
    simp only [hv1, hv2, hv3, dite_true]
    have hsP : evalFrom (parallel A B) x (A.internal + 1 + B.internal) (by simp [parallel]; omega) = 1 := by
      have h : A.internal + 1 + B.internal = (parallel A B).internal + 1 := by simp [parallel]; omega
      rw [evalFrom]; simp [h]
    have hsA : evalFrom A x (A.internal + 1) (by omega) = 1 := by
      rw [evalFrom]; simp
    have hsB : evalFrom B x (1 + B.internal) (by omega) = 1 := by
      have h : 1 + B.internal = B.internal + 1 := by omega
      rw [evalFrom]; simp [h]
    have hedge : (parallel A B).edge ⟨0, by simp [parallel]⟩ ⟨A.internal + 1 + B.internal, by simp [parallel]; omega⟩ =
        EdgeLabel.add
          (A.edge ⟨0, by omega⟩ ⟨A.internal + 1, by omega⟩)
          (B.edge ⟨0, by omega⟩ ⟨B.internal + 1, by omega⟩) := by
      dsimp only [parallel]
      have hvs : A.internal + 1 + B.internal = A.internal + B.internal + 1 := by omega
      simp only [hvs, dite_true]
    have hBeq : (⟨1 + B.internal, by omega⟩ : Fin (B.internal + 2)) = ⟨B.internal + 1, by omega⟩ :=
      Fin.ext (show 1 + B.internal = B.internal + 1 by omega)
    rw [hedge, evalLabel_add, hsP, hsA, hsB, hBeq]
    omega
  dsimp only
  rw [hpartA, hpartB, hpartSink]
  omega

/-- Valiant's recursive translation from an arithmetic formula to an ABP. -/
def formulaToABP {n : Nat} : ArithFormula n → ABP n
  | ArithFormula.const c => singleEdge (EdgeLabel.ofConst c)
  | ArithFormula.var i => singleEdge (EdgeLabel.ofVar i)
  | ArithFormula.add f₁ f₂ => parallel (formulaToABP f₁) (formulaToABP f₂)
  | ArithFormula.mul f₁ f₂ => series (formulaToABP f₁) (formulaToABP f₂)

/-- **Theorem 187d (Valiant's Formula-to-ABP Correctness, 1979)**:
    For every arithmetic formula `φ` and input `x : Fin n → Int`,
    `evalABP (formulaToABP φ) x = evalFormula φ x`. -/
theorem valiant_formula_to_abp_correct {n : Nat} (φ : ArithFormula n) (x : Fin n → Int) :
    evalABP (formulaToABP φ) x = evalFormula φ x := by
  induction φ with
  | const c => simp [formulaToABP, evalABP_singleEdge, evalLabel_ofConst, evalFormula]
  | var i => simp [formulaToABP, evalABP_singleEdge, evalLabel_ofVar, evalFormula]
  | add f₁ f₂ ih₁ ih₂ => simp [formulaToABP, evalABP_parallel, ih₁, ih₂, evalFormula]
  | mul f₁ f₂ ih₁ ih₂ => simp [formulaToABP, evalABP_series, ih₁, ih₂, evalFormula]

/-- **Theorem 187e (Valiant's Formula-to-ABP Linear Size Bound, 1979)**:
    For every arithmetic formula `φ`, `(formulaToABP φ).numVerts ≤ formulaSize φ + 1`. -/
theorem valiant_formula_to_abp_size {n : Nat} (φ : ArithFormula n) :
    (formulaToABP φ).numVerts ≤ formulaSize φ + 1 := by
  induction φ with
  | const _ => simp [formulaToABP, singleEdge, ABP.numVerts, formulaSize]
  | var _ => simp [formulaToABP, singleEdge, ABP.numVerts, formulaSize]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [formulaToABP, parallel, ABP.numVerts, formulaSize] at ih₁ ih₂ ⊢
    omega
  | mul f₁ f₂ ih₁ ih₂ =>
    simp only [formulaToABP, series, ABP.numVerts, formulaSize] at ih₁ ih₂ ⊢
    omega

#print axioms evalABP_singleEdge
#print axioms evalABP_series
#print axioms evalABP_parallel
#print axioms valiant_formula_to_abp_correct
#print axioms valiant_formula_to_abp_size

end ComplexityTheory.ValiantABP
