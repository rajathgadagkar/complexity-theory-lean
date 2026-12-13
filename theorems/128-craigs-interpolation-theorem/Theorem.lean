/-
  Theorem 128: Craig's Interpolation Theorem for Propositional Logic (1957)
  =========================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Proves Craig's Interpolation Theorem constructively:
    If `A → B` is a propositional tautology, there exists a formula `I`
    whose variables lie in `vars(A) ∩ vars(B)` such that both `A → I`
    and `I → B` are tautologies.
-/

namespace ComplexityTheory.CraigInterpolation

/-- Propositional formulas over variable indices `Nat`. -/
inductive Form where
  | bot : Form
  | top : Form
  | var : Nat → Form
  | neg : Form → Form
  | and : Form → Form → Form
  | or  : Form → Form → Form
  | imp : Form → Form → Form

/-- Boolean evaluation under valuation `ρ : Nat → Bool`. -/
def Form.eval (ρ : Nat → Bool) : Form → Bool
  | .bot     => false
  | .top     => true
  | .var v   => ρ v
  | .neg φ   => !(φ.eval ρ)
  | .and φ ψ => φ.eval ρ && ψ.eval ρ
  | .or  φ ψ => φ.eval ρ || ψ.eval ρ
  | .imp φ ψ => !(φ.eval ρ) || ψ.eval ρ

/-- List of variable indices occurring in `φ`. -/
def Form.vars : Form → List Nat
  | .bot     => []
  | .top     => []
  | .var v   => [v]
  | .neg φ   => φ.vars
  | .and φ ψ => φ.vars ++ ψ.vars
  | .or  φ ψ => φ.vars ++ ψ.vars
  | .imp φ ψ => φ.vars ++ ψ.vars

/-- Propositional validity (tautology). -/
def Form.Valid (φ : Form) : Prop :=
  ∀ ρ : Nat → Bool, φ.eval ρ = true

/-- Pointwise update of valuation `ρ` at variable `v`. -/
def update (ρ : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u = v then b else ρ u

/-- Substitute constant `b` (`top` or `bot`) for variable `v` in `φ`. -/
def Form.subst (v : Nat) (b : Bool) : Form → Form
  | .bot     => .bot
  | .top     => .top
  | .var u   => if u = v then (if b then .top else .bot) else .var u
  | .neg φ   => .neg (φ.subst v b)
  | .and φ ψ => .and (φ.subst v b) (ψ.subst v b)
  | .or  φ ψ => .or  (φ.subst v b) (ψ.subst v b)
  | .imp φ ψ => .imp (φ.subst v b) (ψ.subst v b)

/-- Existential projection eliminating variable `v` from `φ`: `φ[v := ⊥] ∨ φ[v := ⊤]`. -/
def Form.elimVar (v : Nat) (φ : Form) : Form :=
  .or (φ.subst v false) (φ.subst v true)

/-- Sequentially eliminate a list of variables from `φ`. -/
def Form.elimVars : List Nat → Form → Form
  | [], φ => φ
  | v :: vs, φ => Form.elimVars vs (φ.elimVar v)

theorem Form.eval_subst (ρ : Nat → Bool) (v : Nat) (b : Bool) (φ : Form) :
    (φ.subst v b).eval ρ = φ.eval (update ρ v b) := by
  induction φ with
  | bot => rfl
  | top => rfl
  | var u =>
    simp only [Form.subst, Form.eval, update]
    by_cases h : u = v
    · simp [h]; cases b <;> rfl
    · simp [h, Form.eval]
  | neg φ ih => simp [Form.subst, Form.eval, ih]
  | and φ ψ ih1 ih2 => simp [Form.subst, Form.eval, ih1, ih2]
  | or φ ψ ih1 ih2 => simp [Form.subst, Form.eval, ih1, ih2]
  | imp φ ψ ih1 ih2 => simp [Form.subst, Form.eval, ih1, ih2]

theorem Form.eval_update_unused (ρ : Nat → Bool) (v : Nat) (b : Bool) (φ : Form)
    (hnot : v ∉ φ.vars) :
    φ.eval (update ρ v b) = φ.eval ρ := by
  induction φ with
  | bot => rfl
  | top => rfl
  | var u =>
    simp only [Form.vars, List.mem_singleton] at hnot
    simp [Form.eval, update, Ne.symm hnot]
  | neg φ ih => simp [Form.eval, ih hnot]
  | and φ ψ ih1 ih2 =>
    simp only [Form.vars, List.mem_append, not_or] at hnot
    simp [Form.eval, ih1 hnot.1, ih2 hnot.2]
  | or φ ψ ih1 ih2 =>
    simp only [Form.vars, List.mem_append, not_or] at hnot
    simp [Form.eval, ih1 hnot.1, ih2 hnot.2]
  | imp φ ψ ih1 ih2 =>
    simp only [Form.vars, List.mem_append, not_or] at hnot
    simp [Form.eval, ih1 hnot.1, ih2 hnot.2]

theorem Form.vars_subst (v : Nat) (b : Bool) (φ : Form) (u : Nat) :
    u ∈ (φ.subst v b).vars → u ∈ φ.vars ∧ u ≠ v := by
  induction φ with
  | bot => simp [Form.subst, Form.vars]
  | top => simp [Form.subst, Form.vars]
  | var w =>
    simp only [Form.subst]
    by_cases h : w = v
    · simp [h]; cases b <;> simp [Form.vars]
    · simp only [h, ↓reduceIte, Form.vars, List.mem_singleton]
      intro hu; subst hu; exact ⟨rfl, h⟩
  | neg φ ih => exact ih
  | and φ ψ ih1 ih2 =>
    simp only [Form.subst, Form.vars, List.mem_append]
    rintro (h | h)
    · exact ⟨Or.inl (ih1 h).1, (ih1 h).2⟩
    · exact ⟨Or.inr (ih2 h).1, (ih2 h).2⟩
  | or φ ψ ih1 ih2 =>
    simp only [Form.subst, Form.vars, List.mem_append]
    rintro (h | h)
    · exact ⟨Or.inl (ih1 h).1, (ih1 h).2⟩
    · exact ⟨Or.inr (ih2 h).1, (ih2 h).2⟩
  | imp φ ψ ih1 ih2 =>
    simp only [Form.subst, Form.vars, List.mem_append]
    rintro (h | h)
    · exact ⟨Or.inl (ih1 h).1, (ih1 h).2⟩
    · exact ⟨Or.inr (ih2 h).1, (ih2 h).2⟩

theorem Form.vars_elimVar (v : Nat) (φ : Form) (u : Nat) :
    u ∈ (φ.elimVar v).vars → u ∈ φ.vars ∧ u ≠ v := by
  simp only [Form.elimVar, Form.vars, List.mem_append]
  rintro (h | h)
  · exact Form.vars_subst v false φ u h
  · exact Form.vars_subst v true φ u h

theorem Form.valid_imp_elimVar (v : Nat) (φ : Form) :
    (Form.imp φ (φ.elimVar v)).Valid := by
  intro ρ
  simp only [Form.eval, Form.elimVar, Form.eval_subst, Bool.or_eq_true, Bool.not_eq_true']
  have hself : update ρ v (ρ v) = ρ := by
    funext u; simp only [update]; split <;> simp_all
  cases hrv : ρ v with
  | false =>
    cases hφ : φ.eval ρ with
    | false => left; rfl
    | true =>
      right; left
      have : update ρ v false = ρ := by rw [← hrv]; exact hself
      rw [this]; exact hφ
  | true =>
    cases hφ : φ.eval ρ with
    | false => left; rfl
    | true =>
      right; right
      have : update ρ v true = ρ := by rw [← hrv]; exact hself
      rw [this]; exact hφ

theorem Form.valid_elimVar_imp (v : Nat) (A B : Form)
    (hnot : v ∉ B.vars) (hAB : (Form.imp A B).Valid) :
    (Form.imp (A.elimVar v) B).Valid := by
  intro ρ
  have h0 := hAB (update ρ v false)
  have h1 := hAB (update ρ v true)
  simp only [Form.eval, Form.eval_update_unused ρ v false B hnot,
    Form.eval_update_unused ρ v true B hnot] at h0 h1
  simp only [Form.eval, Form.elimVar, Form.eval_subst]
  cases hA0 : A.eval (update ρ v false) <;>
  cases hA1 : A.eval (update ρ v true) <;>
  cases hB : B.eval ρ <;>
  simp_all

theorem Form.elimVars_props (vs : List Nat) (A B : Form)
    (hdisj : ∀ v ∈ vs, v ∉ B.vars) (hAB : (Form.imp A B).Valid) :
    (Form.imp A (Form.elimVars vs A)).Valid ∧
    (Form.imp (Form.elimVars vs A) B).Valid ∧
    (∀ u ∈ (Form.elimVars vs A).vars, u ∈ A.vars ∧ u ∉ vs) := by
  induction vs generalizing A with
  | nil =>
    refine ⟨?_, hAB, fun u hu => ⟨hu, by simp⟩⟩
    intro ρ; simp only [Form.elimVars, Form.eval]; cases A.eval ρ <;> rfl
  | cons v vs ih =>
    have hnotB : v ∉ B.vars := hdisj v List.mem_cons_self
    have hstep1 : (Form.imp A (A.elimVar v)).Valid := Form.valid_imp_elimVar v A
    have hstep2 : (Form.imp (A.elimVar v) B).Valid := Form.valid_elimVar_imp v A B hnotB hAB
    obtain ⟨h1, h2, hvars⟩ := ih (A.elimVar v) (fun w hw => hdisj w (List.mem_cons_of_mem v hw)) hstep2
    refine ⟨?_, h2, ?_⟩
    · intro ρ
      have hp1 := hstep1 ρ
      have hp2 := h1 ρ
      simp only [Form.elimVars, Form.eval] at hp1 hp2 ⊢
      cases hA : A.eval ρ <;> cases hE : (A.elimVar v).eval ρ <;> simp_all
    · intro u hu
      obtain ⟨hu1, hunot⟩ := hvars u hu
      obtain ⟨huA, hune⟩ := Form.vars_elimVar v A u hu1
      refine ⟨huA, ?_⟩
      simp [List.mem_cons, hune, hunot]

/-- **Craig's Interpolation Theorem (Propositional Logic, 1957)**:
    For any propositional formulas `A` and `B`, if `A → B` is valid, there exists
    an interpolant `I` using only variables common to `A` and `B` such that
    both `A → I` and `I → B` are valid. -/
theorem craig_interpolation_propositional (A B : Form) (hAB : (Form.imp A B).Valid) :
    ∃ I : Form,
      (Form.imp A I).Valid ∧
      (Form.imp I B).Valid ∧
      (∀ v ∈ I.vars, v ∈ A.vars ∧ v ∈ B.vars) := by
  let extra := A.vars.filter (fun v => !(B.vars.elem v))
  have hdisj : ∀ v ∈ extra, v ∉ B.vars := by
    intro v hv hmem
    rw [List.mem_filter] at hv
    have h2 : B.vars.elem v = false := by simpa using hv.2
    have h3 : B.vars.elem v = true := List.elem_eq_true_of_mem hmem
    rw [h3] at h2; cases h2
  obtain ⟨hAI, hIB, hvars⟩ := Form.elimVars_props extra A B hdisj hAB
  refine ⟨Form.elimVars extra A, hAI, hIB, ?_⟩
  intro v hv
  obtain ⟨hvA, hvnot⟩ := hvars v hv
  refine ⟨hvA, ?_⟩
  cases hmem : B.vars.elem v with
  | true => exact List.mem_of_elem_eq_true hmem
  | false =>
    exfalso
    apply hvnot
    rw [List.mem_filter]
    exact ⟨hvA, by rw [hmem]; rfl⟩

#print axioms craig_interpolation_propositional

end ComplexityTheory.CraigInterpolation
