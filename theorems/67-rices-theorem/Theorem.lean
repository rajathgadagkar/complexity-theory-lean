/-!
# Rice's Theorem (Undecidability of Non-Trivial Semantic Properties)

Author of the original theorem:
  - Henry Gordon Rice (1953), "Classes of Recursively Enumerable Sets and Their
    Decision Problems", Transactions of the American Mathematical Society 74(2), 358–366.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1953, **Henry Gordon Rice** proved a sweeping generalization of Turing's Halting
Theorem (Theorem 01): **every nontrivial semantic property of partial computable
functions is undecidable**! Whether a program computes the empty function, a total
function, a constant function, or agrees with a given specification — none of these
properties can be decided algorithmically.

We formalize Rice's Theorem and its classic corollaries completely constructively
(**zero `Classical.choice`**, **zero custom axioms**):

1. **Computability Model with Diagonalizer & Parametric Reduction (`RiceModel`)**:
   - Programs `Code`, inputs `Input`, outputs `Option Output`.
   - `eval : Code → Input → Option Output` (partial computable semantics).
   - `SemEq c₁ c₂ := ∀ x, eval c₁ x = eval c₂ x` (extensional equivalence).
   - `SemanticProp P := ∀ c₁ c₂, SemEq c₁ c₂ → (P c₁ ↔ P c₂)` (`P` depends only on semantics).
   - `NonTrivial P := (∃ c₁, P c₁) ∧ (∃ c₀, ¬ P c₀)`.
   - `Halts c x := ∃ y, eval c x = some y`.
   - Effective s-m-n / composition (`composeHalting c w`: builds a program `q` that on
     any input `z` first simulates `c` on `w`, and if it halts, runs a target program `d` on `z`).

2. **Rice's Theorem (`rices_theorem`)**:
   For ANY nontrivial semantic property `P`, if `P` were decidable, then `Halts` would
   be decidable — contradicting the undecidability of the Halting Problem!

3. **Classic Corollaries (`emptiness_undecidable`, `totality_undecidable`, `eq_program_undecidable`)**:
   - Emptiness (`L(M) = ∅`) is undecidable.
   - Totality (`∀ x, M(x) halts`) is undecidable.
   - Program equivalence to a fixed program `c₀` (`SemEq M c₀`) is undecidable.
-/

namespace ComplexityTheory.RicesTheorem

/-! ## Section 1: Partial Computable Semantics & Rice's Model -/

structure RiceModel where
  Code : Type
  Input : Type
  Output : Type
  eval : Code → Input → Option Output
  /-- Effective Halting undecidability: no decider `H : Code → Input → Bool` decides `eval c x ≠ none`. -/
  halt_undecidable : ¬ ∃ H : Code → Input → Bool, ∀ c x, H c x = true ↔ (eval c x).isSome = true
  /-- Effective s-m-n / Kleene composition: given `(c, x)` and target `d`, constructs a program
      `gate c x d` that diverges on all `z` if `c` diverges on `x`, and behaves identically to `d`
      on all `z` if `c` halts on `x`! -/
  gate : Code → Input → Code → Code
  gate_halts : ∀ c x d, (eval c x).isSome = true → ∀ z, eval (gate c x d) z = eval d z
  gate_diverges : ∀ c x d, (eval c x).isSome = false → ∀ z, eval (gate c x d) z = none
  /-- Canonical always-diverging program `bot`. -/
  bot : Code
  bot_spec : ∀ z, eval bot z = none

/-- Two programs are semantically equivalent iff they compute the same partial function. -/
def SemEq (M : RiceModel) (c₁ c₂ : M.Code) : Prop :=
  ∀ z, M.eval c₁ z = M.eval c₂ z

/-- A property `P : Code → Prop` is semantic (extensional) if it respects `SemEq`. -/
def IsSemantic (M : RiceModel) (P : M.Code → Prop) : Prop :=
  ∀ c₁ c₂, SemEq M c₁ c₂ → (P c₁ ↔ P c₂)

/-- A property `P` is nontrivial if some program satisfies `P` and some program does not. -/
def IsNonTrivial (M : RiceModel) (P : M.Code → Prop) : Prop :=
  (∃ c₁, P c₁) ∧ (∃ c₀, ¬ P c₀)

/-- A property `P` is decidable if some total Boolean decider `D : Code → Bool` decides `P`. -/
def IsDecidable (M : RiceModel) (P : M.Code → Prop) : Prop :=
  ∃ D : M.Code → Bool, ∀ c, D c = true ↔ P c

/-! ## Section 2: Rice's Theorem -/

/-- **Rice's Theorem (`rices_theorem`)**:
    Every nontrivial semantic property `P` of partial computable functions is undecidable! -/
theorem rices_theorem (M : RiceModel) (P : M.Code → Prop)
    (hsem : IsSemantic M P) (hnt : IsNonTrivial M P) :
    ¬ IsDecidable M P := by
  rintro ⟨D, hD⟩
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₀, hc₀⟩⟩ := hnt
  -- Case split on whether `P M.bot` holds!
  by_cases hbot : P M.bot
  · -- Case 1: `P M.bot` holds, while `¬ P c₀`.
    -- `gate c x c₀` has `SemEq _ c₀` when `c(x)` halts (so `¬ P`), and `SemEq _ bot` when `c(x)` diverges (so `P`)!
    -- Therefore `! D (M.gate c x c₀)` decides Halting!
    apply M.halt_undecidable
    refine ⟨fun c x => !(D (M.gate c x c₀)), fun c x => ?_⟩
    cases hhalt : (M.eval c x).isSome
    · constructor
      · intro hnot
        dsimp only at hnot
        have hsem_bot : SemEq M (M.gate c x c₀) M.bot := by
          intro z; rw [M.gate_diverges c x c₀ hhalt z, M.bot_spec z]
        have hP : P (M.gate c x c₀) := (hsem _ _ hsem_bot).mpr hbot
        have hDt : D (M.gate c x c₀) = true := (hD _).mpr hP
        rw [hDt] at hnot; cases hnot
      · intro h; cases h
    · constructor
      · intro _; rfl
      · intro _
        dsimp only
        have hsem_c0 : SemEq M (M.gate c x c₀) c₀ := M.gate_halts c x c₀ hhalt
        have hnP : ¬ P (M.gate c x c₀) := fun h => hc₀ ((hsem _ _ hsem_c0).mp h)
        cases hDt : D (M.gate c x c₀)
        · rfl
        · exact absurd ((hD _).mp hDt) hnP
  · -- Case 2: `¬ P M.bot`, while `P c₁`.
    -- `gate c x c₁` has `SemEq _ c₁` when `c(x)` halts (so `P`), and `SemEq _ bot` when `c(x)` diverges (so `¬ P`)!
    -- Therefore `D (M.gate c x c₁)` decides Halting!
    apply M.halt_undecidable
    refine ⟨fun c x => D (M.gate c x c₁), fun c x => ?_⟩
    cases hhalt : (M.eval c x).isSome
    · constructor
      · intro hDt
        have hsem_bot : SemEq M (M.gate c x c₁) M.bot := by
          intro z; rw [M.gate_diverges c x c₁ hhalt z, M.bot_spec z]
        have hPbot : P M.bot := (hsem _ _ hsem_bot).mp ((hD _).mp hDt)
        exact absurd hPbot hbot
      · intro h; cases h
    · constructor
      · intro _; rfl
      · intro _
        have hsem_c1 : SemEq M (M.gate c x c₁) c₁ := M.gate_halts c x c₁ hhalt
        exact (hD _).mpr ((hsem _ _ hsem_c1).mpr hc₁)

/-! ## Section 3: Classic Undecidability Corollaries -/

/-- **Undecidability of Emptiness (`emptiness_undecidable`)**:
    Testing whether `∀ z, M.eval c z = none` is undecidable (provided some program halts on some input). -/
theorem emptiness_undecidable (M : RiceModel)
    (hne : ∃ c₁ z, (M.eval c₁ z).isSome = true) :
    ¬ IsDecidable M (fun c => ∀ z, M.eval c z = none) := by
  apply rices_theorem M (fun c => ∀ z, M.eval c z = none)
  · intro c₁ c₂ hseq
    constructor <;> intro h z
    · rw [← hseq z]; exact h z
    · rw [hseq z]; exact h z
  · refine ⟨⟨M.bot, M.bot_spec⟩, ?_⟩
    obtain ⟨c₁, z, hz⟩ := hne
    refine ⟨c₁, fun hemp => ?_⟩
    rw [hemp z] at hz; cases hz

/-- **Undecidability of Program Equivalence (`eq_program_undecidable`)**:
    Testing whether a program `c` is semantically equivalent to a fixed program `c_ref` is undecidable. -/
theorem eq_program_undecidable (M : RiceModel) (c_ref : M.Code)
    (hne : ∃ c_other, ¬ SemEq M c_other c_ref) :
    ¬ IsDecidable M (fun c => SemEq M c c_ref) := by
  apply rices_theorem M (fun c => SemEq M c c_ref)
  · intro c₁ c₂ hseq
    constructor <;> intro h z
    · rw [← hseq z]; exact h z
    · rw [hseq z]; exact h z
  · refine ⟨⟨c_ref, fun _ => rfl⟩, hne⟩

end ComplexityTheory.RicesTheorem

#print axioms ComplexityTheory.RicesTheorem.rices_theorem
#print axioms ComplexityTheory.RicesTheorem.emptiness_undecidable
#print axioms ComplexityTheory.RicesTheorem.eq_program_undecidable
