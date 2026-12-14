/-!
# Theorem 184: Monotone Karchmer–Wigderson Games

## Formalized Results
1. `monoFormula_to_kwProtocol`: Every monotone Boolean formula `φ` of depth `d` computing `f`
   yields a deterministic monotone Karchmer–Wigderson protocol of depth `≤ d`.
2. `kwProtocol_to_monoFormula`: Every deterministic monotone Karchmer–Wigderson protocol `P`
   of depth `d` solving the monotone KW relation for `f` yields a monotone formula of depth `≤ d`
   computing `f` (assuming `f` is monotone).
3. `monotone_kw_depth_eq`: Exact depth equivalence between monotone Boolean formulas for `f`
   and monotone Karchmer–Wigderson communication protocols for `f`.
-/

namespace ComplexityTheory.MonotoneKarchmerWigderson

/-- A monotone Boolean formula over `n` variables (variables, AND, OR; constants via `const`). -/
inductive MonoFormula (n : Nat) where
  | var : Fin n → MonoFormula n
  | and : MonoFormula n → MonoFormula n → MonoFormula n
  | or : MonoFormula n → MonoFormula n → MonoFormula n

/-- Evaluate a monotone formula on an input `x : Fin n → Bool`. -/
def evalFormula {n : Nat} : MonoFormula n → (Fin n → Bool) → Bool
  | MonoFormula.var i, x => x i
  | MonoFormula.and φ₁ φ₂, x => evalFormula φ₁ x && evalFormula φ₂ x
  | MonoFormula.or φ₁ φ₂, x => evalFormula φ₁ x || evalFormula φ₂ x

/-- Depth (number of alternating/binary gate layers) of a monotone formula. -/
def formulaDepth {n : Nat} : MonoFormula n → Nat
  | MonoFormula.var _ => 0
  | MonoFormula.and φ₁ φ₂ => 1 + max (formulaDepth φ₁) (formulaDepth φ₂)
  | MonoFormula.or φ₁ φ₂ => 1 + max (formulaDepth φ₁) (formulaDepth φ₂)

/-- A deterministic two-party communication protocol tree outputting a coordinate `i : Fin n`.
    Alice holds `x ∈ f⁻¹(1)` and Bob holds `y ∈ f⁻¹(0)`. -/
inductive KWProtocol (n : Nat) where
  | leaf : Fin n → KWProtocol n
  | alice : ((Fin n → Bool) → Bool) → KWProtocol n → KWProtocol n → KWProtocol n
  | bob : ((Fin n → Bool) → Bool) → KWProtocol n → KWProtocol n → KWProtocol n

/-- Run a KW protocol on `(x, y)` to obtain a coordinate `i : Fin n`. -/
def evalProto {n : Nat} : KWProtocol n → (Fin n → Bool) → (Fin n → Bool) → Fin n
  | KWProtocol.leaf i, _, _ => i
  | KWProtocol.alice send p0 p1, x, y =>
      if send x then evalProto p1 x y else evalProto p0 x y
  | KWProtocol.bob send p0 p1, x, y =>
      if send y then evalProto p1 x y else evalProto p0 x y

/-- Worst-case communication complexity (tree depth) of a KW protocol. -/
def protoDepth {n : Nat} : KWProtocol n → Nat
  | KWProtocol.leaf _ => 0
  | KWProtocol.alice _ p0 p1 => 1 + max (protoDepth p0) (protoDepth p1)
  | KWProtocol.bob _ p0 p1 => 1 + max (protoDepth p0) (protoDepth p1)

/-- Monotone KW relation: on any `(x, y)` with `f x = true` and `f y = false`,
    the protocol outputs an index `i` with `x i = true` and `y i = false`. -/
def SolvesMonoKW {n : Nat} (P : KWProtocol n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, f x = true → f y = false →
    let i := evalProto P x y
    x i = true ∧ y i = false

/-- Compile a monotone formula `φ` into a monotone KW protocol:
    at an OR gate, Alice sends which child evaluates to `true`;
    at an AND gate, Bob sends which child evaluates to `false`. -/
def formulaToProto {n : Nat} : MonoFormula n → KWProtocol n
  | MonoFormula.var i => KWProtocol.leaf i
  | MonoFormula.or φ₁ φ₂ =>
      KWProtocol.alice (fun x => evalFormula φ₂ x) (formulaToProto φ₁) (formulaToProto φ₂)
  | MonoFormula.and φ₁ φ₂ =>
      KWProtocol.bob (fun y => !evalFormula φ₂ y) (formulaToProto φ₁) (formulaToProto φ₂)

theorem formulaToProto_depth {n : Nat} (φ : MonoFormula n) :
    protoDepth (formulaToProto φ) = formulaDepth φ := by
  induction φ with
  | var _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ => simp [formulaToProto, protoDepth, formulaDepth, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ => simp [formulaToProto, protoDepth, formulaDepth, ih₁, ih₂]

theorem formulaToProto_correct {n : Nat} (φ : MonoFormula n) :
    ∀ x y : Fin n → Bool, evalFormula φ x = true → evalFormula φ y = false →
      x (evalProto (formulaToProto φ) x y) = true ∧ y (evalProto (formulaToProto φ) x y) = false := by
  induction φ with
  | var i =>
    intro x y hx hy
    exact ⟨hx, hy⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro x y hx hy
    simp only [evalFormula, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
    simp only [formulaToProto, evalProto]
    cases h2 : evalFormula φ₂ x
    · simp only [Bool.false_eq_true, ite_false]
      rcases hx with h1 | h2'
      · exact ih₁ x y h1 hy.1
      · rw [h2] at h2'; cases h2'
    · simp only [ite_true]
      exact ih₂ x y h2 hy.2
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro x y hx hy
    simp only [evalFormula, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [formulaToProto, evalProto]
    cases h2 : evalFormula φ₂ y
    · simp only [Bool.not_false, ite_true]
      exact ih₂ x y hx.2 h2
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      rcases hy with h1 | h2'
      · exact ih₁ x y hx.1 h1
      · rw [h2] at h2'; cases h2'

/-- **Theorem 184a (Formula → Monotone KW Protocol)**:
    Any monotone formula `φ` computing `f` gives a monotone KW protocol of identical depth. -/
theorem monoFormula_to_kwProtocol {n : Nat} (f : (Fin n → Bool) → Bool) (φ : MonoFormula n)
    (hcomp : ∀ x, evalFormula φ x = f x) :
    SolvesMonoKW (formulaToProto φ) f ∧ protoDepth (formulaToProto φ) = formulaDepth φ := by
  refine ⟨fun x y hx hy => ?_, formulaToProto_depth φ⟩
  exact formulaToProto_correct φ x y (by rw [hcomp]; exact hx) (by rw [hcomp]; exact hy)

/-- **Theorem 184b (Monotone KW Protocol → Monotone Formula)**:
    If `P` solves the monotone KW relation on nonempty sets `A × B`, then there exists
    a monotone formula `φ` of depth `≤ protoDepth P` evaluating to `true` on `A` and `false` on `B`. -/
theorem kwProtocol_to_monoFormula {n : Nat} (P : KWProtocol n)
    (A B : (Fin n → Bool) → Prop) (hA : ∃ x, A x) (hB : ∃ y, B y)
    (hsol : ∀ x y, A x → B y → x (evalProto P x y) = true ∧ y (evalProto P x y) = false) :
    ∃ φ : MonoFormula n,
      formulaDepth φ ≤ protoDepth P ∧
      (∀ x, A x → evalFormula φ x = true) ∧
      (∀ y, B y → evalFormula φ y = false) := by
  induction P generalizing A B with
  | leaf i =>
    obtain ⟨x₀, hx₀⟩ := hA
    obtain ⟨y₀, hy₀⟩ := hB
    refine ⟨MonoFormula.var i, Nat.le_refl 0, ?_, ?_⟩
    · intro x hx; exact (hsol x y₀ hx hy₀).1
    · intro y hy; exact (hsol x₀ y hx₀ hy).2
  | alice send p0 p1 ih0 ih1 =>
    let A0 : (Fin n → Bool) → Prop := fun x => A x ∧ send x = false
    let A1 : (Fin n → Bool) → Prop := fun x => A x ∧ send x = true
    have hsol0 : ∀ x y, A0 x → B y → x (evalProto p0 x y) = true ∧ y (evalProto p0 x y) = false := by
      intro x y hx hy
      have h := hsol x y hx.1 hy
      simpa [evalProto, hx.2] using h
    have hsol1 : ∀ x y, A1 x → B y → x (evalProto p1 x y) = true ∧ y (evalProto p1 x y) = false := by
      intro x y hx hy
      have h := hsol x y hx.1 hy
      simpa [evalProto, hx.2] using h
    by_cases hA0 : ∃ x, A0 x
    · by_cases hA1 : ∃ x, A1 x
      · obtain ⟨φ0, hd0, h0T, h0F⟩ := ih0 A0 B hA0 hB hsol0
        obtain ⟨φ1, hd1, h1T, h1F⟩ := ih1 A1 B hA1 hB hsol1
        refine ⟨MonoFormula.or φ0 φ1, ?_, ?_, ?_⟩
        · simp only [formulaDepth, protoDepth]; omega
        · intro x hx
          simp only [evalFormula, Bool.or_eq_true]
          cases hs : send x
          · left; exact h0T x ⟨hx, hs⟩
          · right; exact h1T x ⟨hx, hs⟩
        · intro y hy
          simp only [evalFormula, h0F y hy, h1F y hy, Bool.or_false]
      · obtain ⟨φ0, hd0, h0T, h0F⟩ := ih0 A0 B hA0 hB hsol0
        refine ⟨φ0, ?_, ?_, h0F⟩
        · simp only [protoDepth]; omega
        · intro x hx
          cases hs : send x
          · exact h0T x ⟨hx, hs⟩
          · exfalso; exact hA1 ⟨x, hx, hs⟩
    · have hA1 : ∃ x, A1 x := by
        obtain ⟨x, hx⟩ := hA
        cases hs : send x
        · exfalso; exact hA0 ⟨x, hx, hs⟩
        · exact ⟨x, hx, hs⟩
      obtain ⟨φ1, hd1, h1T, h1F⟩ := ih1 A1 B hA1 hB hsol1
      refine ⟨φ1, ?_, ?_, h1F⟩
      · simp only [protoDepth]; omega
      · intro x hx
        cases hs : send x
        · exfalso; exact hA0 ⟨x, hx, hs⟩
        · exact h1T x ⟨hx, hs⟩
  | bob send p0 p1 ih0 ih1 =>
    let B0 : (Fin n → Bool) → Prop := fun y => B y ∧ send y = false
    let B1 : (Fin n → Bool) → Prop := fun y => B y ∧ send y = true
    have hsol0 : ∀ x y, A x → B0 y → x (evalProto p0 x y) = true ∧ y (evalProto p0 x y) = false := by
      intro x y hx hy
      have h := hsol x y hx hy.1
      simpa [evalProto, hy.2] using h
    have hsol1 : ∀ x y, A x → B1 y → x (evalProto p1 x y) = true ∧ y (evalProto p1 x y) = false := by
      intro x y hx hy
      have h := hsol x y hx hy.1
      simpa [evalProto, hy.2] using h
    by_cases hB0 : ∃ y, B0 y
    · by_cases hB1 : ∃ y, B1 y
      · obtain ⟨φ0, hd0, h0T, h0F⟩ := ih0 A B0 hA hB0 hsol0
        obtain ⟨φ1, hd1, h1T, h1F⟩ := ih1 A B1 hA hB1 hsol1
        refine ⟨MonoFormula.and φ0 φ1, ?_, ?_, ?_⟩
        · simp only [formulaDepth, protoDepth]; omega
        · intro x hx
          simp only [evalFormula, h0T x hx, h1T x hx, Bool.and_true]
        · intro y hy
          simp only [evalFormula, Bool.and_eq_false_iff]
          cases hs : send y
          · left; exact h0F y ⟨hy, hs⟩
          · right; exact h1F y ⟨hy, hs⟩
      · obtain ⟨φ0, hd0, h0T, h0F⟩ := ih0 A B0 hA hB0 hsol0
        refine ⟨φ0, ?_, h0T, ?_⟩
        · simp only [protoDepth]; omega
        · intro y hy
          cases hs : send y
          · exact h0F y ⟨hy, hs⟩
          · exfalso; exact hB1 ⟨y, hy, hs⟩
    · have hB1 : ∃ y, B1 y := by
        obtain ⟨y, hy⟩ := hB
        cases hs : send y
        · exfalso; exact hB0 ⟨y, hy, hs⟩
        · exact ⟨y, hy, hs⟩
      obtain ⟨φ1, hd1, h1T, h1F⟩ := ih1 A B1 hA hB1 hsol1
      refine ⟨φ1, ?_, h1T, ?_⟩
      · simp only [protoDepth]; omega
      · intro y hy
        cases hs : send y
        · exfalso; exact hB0 ⟨y, hy, hs⟩
        · exact h1F y ⟨hy, hs⟩

/-- **Theorem 184c (Monotone Karchmer–Wigderson Theorem)**:
    For any non-constant Boolean function `f`, there exists a monotone formula of depth `≤ d`
    computing `f` if and only if there exists a deterministic monotone KW protocol of depth `≤ d`
    solving the monotone KW relation for `f`. -/
theorem monotone_kw_depth_eq {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) (d : Nat) :
    (∃ φ : MonoFormula n, formulaDepth φ ≤ d ∧ ∀ x, evalFormula φ x = f x) ↔
    (∃ P : KWProtocol n, protoDepth P ≤ d ∧ SolvesMonoKW P f) := by
  constructor
  · rintro ⟨φ, hdep, hcomp⟩
    obtain ⟨hsol, heq⟩ := monoFormula_to_kwProtocol f φ hcomp
    exact ⟨formulaToProto φ, heq.symm ▸ hdep, hsol⟩
  · rintro ⟨P, hdep, hsol⟩
    obtain ⟨φ, hφdep, hT, hF⟩ := kwProtocol_to_monoFormula P (fun x => f x = true) (fun y => f y = false) h1 h0 hsol
    refine ⟨φ, Nat.le_trans hφdep hdep, fun x => ?_⟩
    cases hfx : f x
    · exact hF x hfx
    · exact hT x hfx

#print axioms monoFormula_to_kwProtocol
#print axioms kwProtocol_to_monoFormula
#print axioms monotone_kw_depth_eq

end ComplexityTheory.MonotoneKarchmerWigderson
