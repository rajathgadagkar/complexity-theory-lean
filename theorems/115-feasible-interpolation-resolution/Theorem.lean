/-
  Theorem 115: Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution (1995/1997)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Jan Krajíček (1997) and Pavel Pudlák (1997) proved that Resolution admits
  **feasible interpolation**: given a split unsatisfiable CNF formula
    `A(p, q) ∧ B(p, r)`
  (where `p` are shared variables, `q` are private to `A`, and `r` are private
  to `B`) and a Resolution refutation `π` of size `S`, one can extract a Boolean
  circuit `I(p)` of size `S` such that:
    - If `A(p, q)` is satisfiable for some `q`, then `I(p) = false`;
    - If `B(p, r)` is satisfiable for some `r`, then `I(p) = true`.
  (Equivalently, `I(p)` separates the projection of `A` from the projection of `B`.)

  We formalize:
    - `ResProof A B C`: Resolution derivation tree from split CNF `(A, B)`.
    - `extractInterp`: Constructive Krajíček–Pudlák–Sgall interpolant extractor:
      - `axiomA` → `const true`
      - `axiomB` → `const false`
      - `resolve (.privA j)` → `and I₁ I₂`
      - `resolve (.privB k)` → `or I₁ I₂`
      - `resolve (.shared i)` → `ite i I₁ I₂`
    - `extractInterp_size`: Exact size equality `(extractInterp π).size = π.size`.
    - `interp_invariant`: Full inductive soundness invariant on every derived clause.
    - `feasible_interpolation_resolution`: Specialization to a refutation `π : ResProof A B []`,
      yielding an explicit interpolant circuit of size `π.size` separating `A` from `B`.
-/

namespace ComplexityTheory.FeasibleInterpolation

/-- Variables partitioned into shared `p`, `A`-private `q`, and `B`-private `r`. -/
inductive SplitVar (np nq nr : Nat) where
  | shared (i : Fin np) : SplitVar np nq nr
  | privA (j : Fin nq) : SplitVar np nq nr
  | privB (k : Fin nr) : SplitVar np nq nr
  deriving DecidableEq

/-- A literal over `SplitVar`. -/
structure SLit (np nq nr : Nat) where
  var : SplitVar np nq nr
  pos : Bool
  deriving DecidableEq

/-- A clause is a list of literals (disjunction). -/
abbrev SClause (np nq nr : Nat) := List (SLit np nq nr)

/-- Evaluate the `A`-side literals (shared + `privA`) of a clause `C`. -/
def evalA {np nq nr : Nat} (C : SClause np nq nr)
    (αp : Fin np → Bool) (αq : Fin nq → Bool) : Bool :=
  C.any (fun l =>
    match l.var with
    | .shared i => if l.pos then αp i else !αp i
    | .privA j => if l.pos then αq j else !αq j
    | .privB _ => false)

/-- Evaluate the `B`-side literals (shared + `privB`) of a clause `C`. -/
def evalB {np nq nr : Nat} (C : SClause np nq nr)
    (αp : Fin np → Bool) (αr : Fin nr → Bool) : Bool :=
  C.any (fun l =>
    match l.var with
    | .shared i => if l.pos then αp i else !αp i
    | .privA _ => false
    | .privB k => if l.pos then αr k else !αr k)

/-- Resolution derivation tree of clause `C` from split CNF `(A, B)`. -/
inductive ResProof {np nq nr : Nat}
    (A B : List (SClause np nq nr)) : SClause np nq nr → Type where
  | axiomA (C : SClause np nq nr) (hmem : C ∈ A) : ResProof A B C
  | axiomB (C : SClause np nq nr) (hmem : C ∈ B) : ResProof A B C
  | resolve (v : SplitVar np nq nr) (C₁ C₂ C : SClause np nq nr)
      (p₁ : ResProof A B C₁) (p₂ : ResProof A B C₂)
      (hres₁ : ∀ l ∈ C₁, l ≠ ⟨v, true⟩ → l ∈ C)
      (hres₂ : ∀ l ∈ C₂, l ≠ ⟨v, false⟩ → l ∈ C) :
      ResProof A B C

/-- Size of a Resolution proof tree. -/
def ResProof.size {np nq nr : Nat} {A B : List (SClause np nq nr)} :
    {C : SClause np nq nr} → ResProof A B C → Nat
  | _, .axiomA _ _ => 1
  | _, .axiomB _ _ => 1
  | _, .resolve _ _ _ _ p₁ p₂ _ _ => 1 + p₁.size + p₂.size

/-- Interpolant circuit over shared variables `Fin np`. -/
inductive InterpCircuit (np : Nat) where
  | const (b : Bool) : InterpCircuit np
  | and (l r : InterpCircuit np) : InterpCircuit np
  | or (l r : InterpCircuit np) : InterpCircuit np
  | ite (i : Fin np) (t f : InterpCircuit np) : InterpCircuit np

def InterpCircuit.eval {np : Nat} : InterpCircuit np → (Fin np → Bool) → Bool
  | .const b, _ => b
  | .and l r, αp => l.eval αp && r.eval αp
  | .or l r, αp => l.eval αp || r.eval αp
  | .ite i t f, αp => if αp i then t.eval αp else f.eval αp

def InterpCircuit.size {np : Nat} : InterpCircuit np → Nat
  | .const _ => 1
  | .and l r => 1 + l.size + r.size
  | .or l r => 1 + l.size + r.size
  | .ite _ t f => 1 + t.size + f.size

/-- Krajíček–Pudlák–Sgall interpolant extractor. -/
def extractInterp {np nq nr : Nat} {A B : List (SClause np nq nr)} :
    {C : SClause np nq nr} → ResProof A B C → InterpCircuit np
  | _, .axiomA _ _ => .const true
  | _, .axiomB _ _ => .const false
  | _, .resolve (.privA _) _ _ _ p₁ p₂ _ _ => .and (extractInterp p₁) (extractInterp p₂)
  | _, .resolve (.privB _) _ _ _ p₁ p₂ _ _ => .or (extractInterp p₁) (extractInterp p₂)
  | _, .resolve (.shared i) _ _ _ p₁ p₂ _ _ => .ite i (extractInterp p₂) (extractInterp p₁)

/-- Theorem 1 (Exact Linear Interpolant Size):
    `(extractInterp π).size = π.size`. -/
theorem extractInterp_size {np nq nr : Nat} {A B : List (SClause np nq nr)}
    {C : SClause np nq nr} (π : ResProof A B C) :
    (extractInterp π).size = π.size := by
  induction π with
  | axiomA _ _ => rfl
  | axiomB _ _ => rfl
  | resolve v _ _ _ _ _ _ _ ih₁ ih₂ =>
    cases v <;> simp [extractInterp, InterpCircuit.size, ResProof.size, ih₁, ih₂] <;> omega

private theorem evalA_false_of_subset {np nq nr : Nat}
    {C₁ C : SClause np nq nr} {αp : Fin np → Bool} {αq : Fin nq → Bool}
    (hC : evalA C αp αq = false)
    (hsub : ∀ l ∈ C₁, l ∈ C ∨ (match l.var with
      | .shared i => if l.pos then αp i else !αp i
      | .privA j => if l.pos then αq j else !αq j
      | .privB _ => false) = false) :
    evalA C₁ αp αq = false := by
  unfold evalA at hC ⊢
  cases h : C₁.any _ with
  | false => rfl
  | true =>
    rw [List.any_eq_true] at h
    obtain ⟨l, hlC₁, hlt⟩ := h
    rcases hsub l hlC₁ with hlC | hlf
    · have : C.any (fun l => match l.var with
          | .shared i => if l.pos then αp i else !αp i
          | .privA j => if l.pos then αq j else !αq j
          | .privB _ => false) = true := List.any_eq_true.mpr ⟨l, hlC, hlt⟩
      rw [hC] at this; cases this
    · rw [hlf] at hlt; cases hlt

private theorem evalB_false_of_subset {np nq nr : Nat}
    {C₁ C : SClause np nq nr} {αp : Fin np → Bool} {αr : Fin nr → Bool}
    (hC : evalB C αp αr = false)
    (hsub : ∀ l ∈ C₁, l ∈ C ∨ (match l.var with
      | .shared i => if l.pos then αp i else !αp i
      | .privA _ => false
      | .privB k => if l.pos then αr k else !αr k) = false) :
    evalB C₁ αp αr = false := by
  unfold evalB at hC ⊢
  cases h : C₁.any _ with
  | false => rfl
  | true =>
    rw [List.any_eq_true] at h
    obtain ⟨l, hlC₁, hlt⟩ := h
    rcases hsub l hlC₁ with hlC | hlf
    · have : C.any (fun l => match l.var with
          | .shared i => if l.pos then αp i else !αp i
          | .privA _ => false
          | .privB k => if l.pos then αr k else !αr k) = true := List.any_eq_true.mpr ⟨l, hlC, hlt⟩
      rw [hC] at this; cases this
    · rw [hlf] at hlt; cases hlt

/-- Theorem 2 (Krajíček–Pudlák–Sgall Inductive Invariant):
    For every Resolution derivation `π : ResProof A B C` and shared assignment `αp`:
    - If `A` is satisfied by `(αp, αq)` and `evalA C αp αq = false`, then `(extractInterp π).eval αp = false`.
    - If `B` is satisfied by `(αp, αr)` and `evalB C αp αr = false`, then `(extractInterp π).eval αp = true`. -/
theorem interp_invariant {np nq nr : Nat} {A B : List (SClause np nq nr)}
    {C : SClause np nq nr} (π : ResProof A B C) (αp : Fin np → Bool) :
    ((∃ αq, (∀ Ca ∈ A, evalA Ca αp αq = true) ∧ evalA C αp αq = false) →
      (extractInterp π).eval αp = false) ∧
    ((∃ αr, (∀ Cb ∈ B, evalB Cb αp αr = true) ∧ evalB C αp αr = false) →
      (extractInterp π).eval αp = true) := by
  induction π with
  | axiomA C hmem =>
    constructor
    · rintro ⟨αq, hA, hC⟩
      have := hA C hmem
      rw [hC] at this; cases this
    · intro _; rfl
  | axiomB C hmem =>
    constructor
    · intro _; rfl
    · rintro ⟨αr, hB, hC⟩
      have := hB C hmem
      rw [hC] at this; cases this
  | resolve v C₁ C₂ C p₁ p₂ hres₁ hres₂ ih₁ ih₂ =>
    cases v with
    | privA j =>
      simp only [extractInterp, InterpCircuit.eval]
      constructor
      · rintro ⟨αq, hA, hC⟩
        cases hq : αq j with
        | false =>
          have h1 : evalA C₁ αp αq = false := by
            apply evalA_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.privA j, true⟩
            · right; subst hlp; simp [hq]
            · left; exact hres₁ l hl hlp
          rw [ih₁.1 ⟨αq, hA, h1⟩]; rfl
        | true =>
          have h2 : evalA C₂ αp αq = false := by
            apply evalA_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.privA j, false⟩
            · right; subst hlp; simp [hq]
            · left; exact hres₂ l hl hlp
          rw [ih₂.1 ⟨αq, hA, h2⟩, Bool.and_false]
      · rintro ⟨αr, hB, hC⟩
        have h1 : evalB C₁ αp αr = false := by
          apply evalB_false_of_subset hC
          intro l hl
          by_cases hlp : l = ⟨.privA j, true⟩
          · right; subst hlp; rfl
          · left; exact hres₁ l hl hlp
        have h2 : evalB C₂ αp αr = false := by
          apply evalB_false_of_subset hC
          intro l hl
          by_cases hlp : l = ⟨.privA j, false⟩
          · right; subst hlp; rfl
          · left; exact hres₂ l hl hlp
        rw [ih₁.2 ⟨αr, hB, h1⟩, ih₂.2 ⟨αr, hB, h2⟩]; rfl
    | privB k =>
      simp only [extractInterp, InterpCircuit.eval]
      constructor
      · rintro ⟨αq, hA, hC⟩
        have h1 : evalA C₁ αp αq = false := by
          apply evalA_false_of_subset hC
          intro l hl
          by_cases hlp : l = ⟨.privB k, true⟩
          · right; subst hlp; rfl
          · left; exact hres₁ l hl hlp
        have h2 : evalA C₂ αp αq = false := by
          apply evalA_false_of_subset hC
          intro l hl
          by_cases hlp : l = ⟨.privB k, false⟩
          · right; subst hlp; rfl
          · left; exact hres₂ l hl hlp
        rw [ih₁.1 ⟨αq, hA, h1⟩, ih₂.1 ⟨αq, hA, h2⟩]; rfl
      · rintro ⟨αr, hB, hC⟩
        cases hr : αr k with
        | false =>
          have h1 : evalB C₁ αp αr = false := by
            apply evalB_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.privB k, true⟩
            · right; subst hlp; simp [hr]
            · left; exact hres₁ l hl hlp
          rw [ih₁.2 ⟨αr, hB, h1⟩]; rfl
        | true =>
          have h2 : evalB C₂ αp αr = false := by
            apply evalB_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.privB k, false⟩
            · right; subst hlp; simp [hr]
            · left; exact hres₂ l hl hlp
          rw [ih₂.2 ⟨αr, hB, h2⟩, Bool.or_true]
    | shared i =>
      simp only [extractInterp, InterpCircuit.eval]
      cases hp : αp i with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro ⟨αq, hA, hC⟩
          have h1 : evalA C₁ αp αq = false := by
            apply evalA_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.shared i, true⟩
            · right; subst hlp; simp [hp]
            · left; exact hres₁ l hl hlp
          exact ih₁.1 ⟨αq, hA, h1⟩
        · rintro ⟨αr, hB, hC⟩
          have h1 : evalB C₁ αp αr = false := by
            apply evalB_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.shared i, true⟩
            · right; subst hlp; simp [hp]
            · left; exact hres₁ l hl hlp
          exact ih₁.2 ⟨αr, hB, h1⟩
      | true =>
        simp only [↓reduceIte]
        constructor
        · rintro ⟨αq, hA, hC⟩
          have h2 : evalA C₂ αp αq = false := by
            apply evalA_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.shared i, false⟩
            · right; subst hlp; simp [hp]
            · left; exact hres₂ l hl hlp
          exact ih₂.1 ⟨αq, hA, h2⟩
        · rintro ⟨αr, hB, hC⟩
          have h2 : evalB C₂ αp αr = false := by
            apply evalB_false_of_subset hC
            intro l hl
            by_cases hlp : l = ⟨.shared i, false⟩
            · right; subst hlp; simp [hp]
            · left; exact hres₂ l hl hlp
          exact ih₂.2 ⟨αr, hB, h2⟩

/-- Theorem 3 (Feasible Interpolation for Resolution — Krajíček 1997, Pudlák 1997):
    Every Resolution refutation `π : ResProof A B []` of a split unsatisfiable
    CNF `A(p, q) ∧ B(p, r)` yields an explicit Boolean circuit `I` over `p` of
    exact size `π.size` that outputs `false` whenever `∃ q, A(p, q)` and `true`
    whenever `∃ r, B(p, r)`. -/
theorem feasible_interpolation_resolution {np nq nr : Nat}
    {A B : List (SClause np nq nr)} (π : ResProof A B []) :
    ∃ I : InterpCircuit np,
      I.size = π.size ∧
      (∀ αp, (∃ αq, ∀ Ca ∈ A, evalA Ca αp αq = true) → I.eval αp = false) ∧
      (∀ αp, (∃ αr, ∀ Cb ∈ B, evalB Cb αp αr = true) → I.eval αp = true) := by
  refine ⟨extractInterp π, extractInterp_size π, ?_, ?_⟩
  · intro αp ⟨αq, hA⟩
    exact (interp_invariant π αp).1 ⟨αq, hA, rfl⟩
  · intro αp ⟨αr, hB⟩
    exact (interp_invariant π αp).2 ⟨αr, hB, rfl⟩

end ComplexityTheory.FeasibleInterpolation

#print axioms ComplexityTheory.FeasibleInterpolation.extractInterp_size
#print axioms ComplexityTheory.FeasibleInterpolation.interp_invariant
#print axioms ComplexityTheory.FeasibleInterpolation.feasible_interpolation_resolution
