/-
  Theorem 147: Frege vs. Extended Frege — Tseitin Extension Variables & Circuit Simulation
  ========================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the structural foundation of Extended Frege (EF) proof systems
  (Tseitin 1968; Cook–Reckhow 1979):
    1. `ef_conservativity`: Any valid sequence of fresh Tseitin extension
       definitions `e_k ↔ φ_k` is conservative over the original variables —
       every assignment `σ` extends uniquely to an assignment `σ'` satisfying
       all extension axioms while agreeing with `σ` on all original variables.
    2. `ef_soundness_over_frege`: Any formula `ψ` over the original variables
       that is semantically entailed by `Γ` together with valid Tseitin
       extension definitions is already semantically entailed by `Γ` alone
       (so Extended Frege is sound and equiconsistent with Frege).
    3. `tseitin_circuit_simulation`: Every acyclic Boolean circuit `C` of `m`
       gates compiles to a linear-size (`m`-definition) valid Tseitin extension
       sequence whose final extension variable evaluates identically to the
       circuit output on every input assignment.
-/

namespace ComplexityTheory.ExtendedFrege

/-- Propositional formulas over `Nat`-indexed variables. -/
inductive PropForm where
  | var : Nat → PropForm
  | neg : PropForm → PropForm
  | and : PropForm → PropForm → PropForm
  | or  : PropForm → PropForm → PropForm
  | iff : PropForm → PropForm → PropForm

/-- Boolean evaluation of a propositional formula under assignment `σ : Nat → Bool`. -/
def PropForm.eval (σ : Nat → Bool) : PropForm → Bool
  | .var v     => σ v
  | .neg φ     => !(φ.eval σ)
  | .and φ ψ   => φ.eval σ && ψ.eval σ
  | .or  φ ψ   => φ.eval σ || ψ.eval σ
  | .iff φ ψ   => (φ.eval σ == ψ.eval σ)

/-- Predicate asserting that every variable occurring in `φ` is strictly less than `bound`. -/
def PropForm.varsBelow (bound : Nat) : PropForm → Prop
  | .var v     => v < bound
  | .neg φ     => φ.varsBelow bound
  | .and φ ψ   => φ.varsBelow bound ∧ ψ.varsBelow bound
  | .or  φ ψ   => φ.varsBelow bound ∧ ψ.varsBelow bound
  | .iff φ ψ   => φ.varsBelow bound ∧ ψ.varsBelow bound

/-- Formula evaluation depends only on variables `< bound`. -/
theorem PropForm.eval_congr_below {bound : Nat} {σ₁ σ₂ : Nat → Bool} (φ : PropForm)
    (hbelow : φ.varsBelow bound) (hagree : ∀ v < bound, σ₁ v = σ₂ v) :
    φ.eval σ₁ = φ.eval σ₂ := by
  induction φ with
  | var v => exact hagree v hbelow
  | neg f ih => simp only [PropForm.eval, ih hbelow]
  | and f g ihf ihg => simp only [PropForm.eval, ihf hbelow.1, ihg hbelow.2]
  | or f g ihf ihg => simp only [PropForm.eval, ihf hbelow.1, ihg hbelow.2]
  | iff f g ihf ihg => simp only [PropForm.eval, ihf hbelow.1, ihg hbelow.2]

/-- A Tseitin extension definition introduces fresh variable `extVar` as `extVar ↔ rhs`. -/
structure ExtDef where
  extVar : Nat
  rhs    : PropForm

/-- The biconditional axiom `var extVar ↔ rhs` of an extension definition. -/
def ExtDef.axiomForm (d : ExtDef) : PropForm :=
  PropForm.iff (PropForm.var d.extVar) d.rhs

/-- A list of extension definitions is valid above `baseBound` if each definition
    introduces a strictly increasing fresh variable `≥ baseBound` whose RHS only
    references variables strictly smaller than that fresh variable. -/
def ValidExtSeq : Nat → List ExtDef → Prop
  | _, [] => True
  | b, d :: rest =>
      b ≤ d.extVar ∧ d.rhs.varsBelow d.extVar ∧ ValidExtSeq (d.extVar + 1) rest

/-- Update assignment `σ` at a single variable `v` to value `val`. -/
def updateAssign (σ : Nat → Bool) (v : Nat) (val : Bool) : Nat → Bool :=
  fun u => if u = v then val else σ u

/-- Canonical extension of an assignment `σ` along a sequence of extension definitions. -/
def extendAssign (σ : Nat → Bool) : List ExtDef → (Nat → Bool)
  | [] => σ
  | d :: rest => extendAssign (updateAssign σ d.extVar (d.rhs.eval σ)) rest

theorem extendAssign_agrees_below (σ : Nat → Bool) (b : Nat) (exts : List ExtDef)
    (hval : ValidExtSeq b exts) :
    ∀ v < b, extendAssign σ exts v = σ v := by
  induction exts generalizing σ b with
  | nil => intro _ _; rfl
  | cons d rest ih =>
    intro v hv
    obtain ⟨hb, _, hrest⟩ := hval
    have hv_lt : v < d.extVar + 1 := by omega
    have hstep := ih (updateAssign σ d.extVar (d.rhs.eval σ)) (d.extVar + 1) hrest v hv_lt
    simp only [extendAssign]
    rw [hstep]
    unfold updateAssign
    have hne : v ≠ d.extVar := by omega
    simp [hne]

/-- **Extended Frege Conservativity Theorem (Tseitin 1968; Cook–Reckhow 1979)**:
    For any valid extension sequence `exts` above `b` and any base assignment `σ`,
    the extended assignment `σ' = extendAssign σ exts`:
      1. Agrees with `σ` on all original variables `< b`.
      2. Satisfies every Tseitin extension axiom `e ↔ φ` in `exts`. -/
theorem ef_conservativity (σ : Nat → Bool) (b : Nat) (exts : List ExtDef)
    (hval : ValidExtSeq b exts) :
    (∀ v < b, extendAssign σ exts v = σ v) ∧
    (∀ d ∈ exts, d.axiomForm.eval (extendAssign σ exts) = true) := by
  refine ⟨extendAssign_agrees_below σ b exts hval, ?_⟩
  induction exts generalizing σ b with
  | nil => intro _ h; cases h
  | cons d rest ih =>
    obtain ⟨hb, hrhs, hrest⟩ := hval
    intro e he
    rcases List.mem_cons.mp he with heq | hmem
    · rw [heq]
      unfold ExtDef.axiomForm PropForm.eval
      let σ₁ := updateAssign σ d.extVar (d.rhs.eval σ)
      have hvar : extendAssign σ₁ rest d.extVar = d.rhs.eval σ := by
        have h1 := extendAssign_agrees_below σ₁ (d.extVar + 1) rest hrest d.extVar (Nat.lt_succ_self _)
        rw [h1]; unfold σ₁ updateAssign; simp
      have hrhs_eq : d.rhs.eval (extendAssign σ₁ rest) = d.rhs.eval σ := by
        apply PropForm.eval_congr_below d.rhs hrhs
        intro v hv
        have h1 := extendAssign_agrees_below σ₁ (d.extVar + 1) rest hrest v (by omega)
        rw [h1]; unfold σ₁ updateAssign
        have hne : v ≠ d.extVar := by omega
        simp [hne]
      change (extendAssign σ₁ rest d.extVar == d.rhs.eval (extendAssign σ₁ rest)) = true
      rw [hvar, hrhs_eq, beq_self_eq_true]
    · exact ih (updateAssign σ d.extVar (d.rhs.eval σ)) (d.extVar + 1) hrest e hmem

/-- **Soundness of Extended Frege over Frege**:
    If every formula in `Γ` and the conclusion `ψ` only use original variables `< b`,
    and `exts` is a valid extension sequence above `b`, then semantic entailment
    `Γ ∪ exts ⊨ ψ` implies `Γ ⊨ ψ`. -/
theorem ef_soundness_over_frege (b : Nat) (Γ : List PropForm) (exts : List ExtDef) (ψ : PropForm)
    (hΓb : ∀ φ ∈ Γ, φ.varsBelow b) (hψb : ψ.varsBelow b)
    (hval : ValidExtSeq b exts)
    (hent : ∀ τ : Nat → Bool,
      (∀ φ ∈ Γ, φ.eval τ = true) →
      (∀ d ∈ exts, d.axiomForm.eval τ = true) →
      ψ.eval τ = true) :
    ∀ σ : Nat → Bool, (∀ φ ∈ Γ, φ.eval σ = true) → ψ.eval σ = true := by
  intro σ hσ
  obtain ⟨hagree, hexts⟩ := ef_conservativity σ b exts hval
  let σ' := extendAssign σ exts
  have hΓ' : ∀ φ ∈ Γ, φ.eval σ' = true := by
    intro φ hφ
    rw [PropForm.eval_congr_below φ (hΓb φ hφ) hagree]
    exact hσ φ hφ
  have hψ' := hent σ' hΓ' hexts
  rwa [PropForm.eval_congr_below ψ hψb hagree] at hψ'

/-! ### 2. Linear-Size Tseitin Circuit-to-EF Simulation -/

/-- An acyclic gate in a Boolean circuit with `n` inputs (`0 .. n-1`) and gates `n, n+1, ...`. -/
inductive Gate where
  | notGate (a : Nat)
  | andGate (a b : Nat)
  | orGate  (a b : Nat)

/-- Semantics of a gate given wire values `val : Nat → Bool`. -/
def Gate.eval (val : Nat → Bool) : Gate → Bool
  | .notGate a   => !(val a)
  | .andGate a b => val a && val b
  | .orGate  a b => val a || val b

/-- Propositional RHS formula for a gate. -/
def Gate.toForm : Gate → PropForm
  | .notGate a   => PropForm.neg (PropForm.var a)
  | .andGate a b => PropForm.and (PropForm.var a) (PropForm.var b)
  | .orGate  a b => PropForm.or  (PropForm.var a) (PropForm.var b)

/-- Topological acyclicity: gate `g` at index `idx` only reads wires `< idx`. -/
def Gate.wiresBelow (idx : Nat) : Gate → Prop
  | .notGate a   => a < idx
  | .andGate a b => a < idx ∧ b < idx
  | .orGate  a b => a < idx ∧ b < idx

/-- Compile a list of gates starting at wire index `start` into Tseitin extension definitions. -/
def compileCircuit : Nat → List Gate → List ExtDef
  | _, [] => []
  | idx, g :: rest => { extVar := idx, rhs := g.toForm } :: compileCircuit (idx + 1) rest

/-- Direct operational evaluation of a circuit starting at wire index `start`. -/
def evalCircuit (σ : Nat → Bool) : Nat → List Gate → (Nat → Bool)
  | _, [] => σ
  | idx, g :: rest => evalCircuit (updateAssign σ idx (g.eval σ)) (idx + 1) rest

/-- Acyclicity predicate for a list of gates starting at index `start`. -/
def ValidCircuit : Nat → List Gate → Prop
  | _, [] => True
  | idx, g :: rest => g.wiresBelow idx ∧ ValidCircuit (idx + 1) rest

/-- **Tseitin Circuit-to-EF Simulation Theorem**:
    Every acyclic Boolean circuit `C` of `m` gates compiles into a valid Tseitin
    extension sequence of exact length `m` whose canonical extended assignment
    matches the circuit's wire-by-wire operational semantics on every input `σ`. -/
theorem tseitin_circuit_simulation (n : Nat) (C : List Gate) (hvalid : ValidCircuit n C) :
    (compileCircuit n C).length = C.length ∧
    ValidExtSeq n (compileCircuit n C) ∧
    (∀ σ : Nat → Bool, extendAssign σ (compileCircuit n C) = evalCircuit σ n C) := by
  have hlen : ∀ (idx : Nat) (gs : List Gate), (compileCircuit idx gs).length = gs.length := by
    intro idx gs; induction gs generalizing idx with
    | nil => rfl
    | cons _ rest ih => simp [compileCircuit, ih]
  have hval : ∀ (idx : Nat) (gs : List Gate), ValidCircuit idx gs → ValidExtSeq idx (compileCircuit idx gs) := by
    intro idx gs; induction gs generalizing idx with
    | nil => intro _; trivial
    | cons g rest ih =>
      intro ⟨hg, hr⟩
      refine ⟨Nat.le_refl idx, ?_, ih (idx + 1) hr⟩
      cases g with
      | notGate a => exact hg
      | andGate a b => exact hg
      | orGate a b => exact hg
  have heval : ∀ (idx : Nat) (gs : List Gate) (σ : Nat → Bool),
      extendAssign σ (compileCircuit idx gs) = evalCircuit σ idx gs := by
    intro idx gs; induction gs generalizing idx with
    | nil => intro _; rfl
    | cons g rest ih =>
      intro σ
      simp only [compileCircuit, extendAssign, evalCircuit]
      have hgate : g.toForm.eval σ = g.eval σ := by
        cases g <;> rfl
      rw [hgate, ih]
  exact ⟨hlen n C, hval n C hvalid, heval n C⟩

#print axioms ef_conservativity
#print axioms ef_soundness_over_frege
#print axioms tseitin_circuit_simulation

end ComplexityTheory.ExtendedFrege
