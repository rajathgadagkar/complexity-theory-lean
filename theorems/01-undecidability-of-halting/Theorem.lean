/-!
# Theorem 1: Undecidability of the Halting Problem (Turing–Cantor Diagonalization)

This file formalizes:
1. Cantor's abstract diagonal theorem (`cantor_no_surjection`).
2. An abstract model of computation with injective machine/input pairing,
   universal evaluation, and effective combinators (diagonalization, negation,
   and parallel dovetailing).
3. Turing's Theorem (1936): the Halting Problem `HALT` is undecidable
   (`halting_undecidable`).
4. Post's Theorem (1944): a language is decidable iff both it and its complement
   are Turing-recognizable (`decidable_iff_recognizable_and_co_recognizable`).
5. Corollary: if `HALT` is Turing-recognizable (via a universal simulator), then
   its complement `HALTᶜ` is not Turing-recognizable (`halt_compl_not_recognizable`).

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.Halting

/-- Cantor's abstract diagonal theorem: no function `α → (α → Bool)` is surjective.
    This is the set-theoretic core underlying Turing's diagonalization table. -/
theorem cantor_no_surjection {α : Type} (f : α → α → Bool) :
    ¬ Function.Surjective f := by
  intro hsurj
  let diag : α → Bool := fun a => !(f a a)
  obtain ⟨a, ha⟩ := hsurj diag
  have h := congrFun ha a
  simp only [diag] at h
  cases hfa : f a a <;> simp [hfa] at h

/-- An abstract computability model capturing Turing machines encoded as strings,
    universal evaluation, injective pairing, and standard effective combinators. -/
structure ComputabilityModel where
  /-- Type of encoded machines and input strings (`{0,1}*`). -/
  Code : Type
  /-- Universal evaluator: `eval α x = some b` if `M_α(x)` halts with output `b`,
      and `eval α x = none` if `M_α(x)` diverges. -/
  eval : Code → Code → Option Bool
  /-- Injective self-delimiting pairing function `⌊α, x⌋`. -/
  pair : Code → Code → Code
  pair_inj : ∀ {a₁ b₁ a₂ b₂ : Code}, pair a₁ b₁ = pair a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  /-- Effective diagonalizer: given a candidate decider `H`, constructs a machine
      `D` that on input `α` runs `H(⌊α, α⌋)`, loops if `H` outputs `true`,
      and halts with `true` if `H` outputs `false`. -/
  diagonalize : Code → Code
  diagonalize_spec : ∀ (H α : Code),
    (eval H (pair α α) = some true → eval (diagonalize H) α = none) ∧
    (eval H (pair α α) = some false → eval (diagonalize H) α = some true)
  /-- Effective output negation for deciders. -/
  negate : Code → Code
  negate_spec : ∀ (m x : Code) (b : Bool),
    eval m x = some b → eval (negate m) x = some (!b)
  /-- Parallel dovetailing of two recognizers `m₁` (for `L`) and `m₂` (for `Lᶜ`). -/
  dovetail : Code → Code → Code
  dovetail_spec : ∀ (m₁ m₂ x : Code),
    (eval m₁ x = some true → eval m₂ x ≠ some true → eval (dovetail m₁ m₂) x = some true) ∧
    (eval m₂ x = some true → eval m₁ x ≠ some true → eval (dovetail m₁ m₂) x = some false)

/-- A language is a predicate on `Code`. -/
def Language (M : ComputabilityModel) := M.Code → Prop

/-- The complement of a language. -/
def Compl {M : ComputabilityModel} (L : Language M) : Language M :=
  fun x => ¬ L x

/-- Machine `m` decides language `L` if it halts on every input `x`,
    outputting `true` iff `x ∈ L` and `false` iff `x ∉ L`. -/
def Decides (M : ComputabilityModel) (m : M.Code) (L : Language M) : Prop :=
  ∀ x, (L x → M.eval m x = some true) ∧ (¬ L x → M.eval m x = some false)

/-- A language is decidable (recursive) if some machine decides it. -/
def DecidableLang (M : ComputabilityModel) (L : Language M) : Prop :=
  ∃ m, Decides M m L

/-- Machine `m` recognizes language `L` if for every input `x`,
    `M_m(x)` halts with output `true` iff `x ∈ L`. -/
def Recognizes (M : ComputabilityModel) (m : M.Code) (L : Language M) : Prop :=
  ∀ x, L x ↔ M.eval m x = some true

/-- A language is Turing-recognizable (recursively enumerable) if some machine recognizes it. -/
def RecognizableLang (M : ComputabilityModel) (L : Language M) : Prop :=
  ∃ m, Recognizes M m L

/-- The Halting Problem: `HALT = { ⌊α, x⌋ : M_α halts on input x }`. -/
def HaltLang (M : ComputabilityModel) : Language M :=
  fun z => ∃ α x, z = M.pair α x ∧ (M.eval α x).isSome

/-- Every decider is a recognizer. -/
theorem decides_implies_recognizes (M : ComputabilityModel) (m : M.Code) (L : Language M)
    (h : Decides M m L) : Recognizes M m L := by
  intro x
  constructor
  · exact (h x).1
  · intro hev
    by_cases hx : L x
    · exact hx
    · have hf := (h x).2 hx
      rw [hf] at hev
      cases hev

/-- Every decidable language is Turing-recognizable. -/
theorem decidable_implies_recognizable (M : ComputabilityModel) (L : Language M)
    (h : DecidableLang M L) : RecognizableLang M L := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, decides_implies_recognizes M m L hm⟩

/-- Decidable languages are closed under complement. -/
theorem decidable_compl (M : ComputabilityModel) (L : Language M)
    (h : DecidableLang M L) : DecidableLang M (Compl L) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨M.negate m, fun x => ⟨?_, ?_⟩⟩
  · intro hnot
    exact M.negate_spec m x false ((hm x).2 hnot)
  · intro hnn
    have hx : L x := Classical.byContradiction hnn
    exact M.negate_spec m x true ((hm x).1 hx)

/-- Post's Theorem (1944): A language is decidable if and only if both it and its
    complement are Turing-recognizable. -/
theorem decidable_iff_recognizable_and_co_recognizable (M : ComputabilityModel) (L : Language M) :
    DecidableLang M L ↔ RecognizableLang M L ∧ RecognizableLang M (Compl L) := by
  constructor
  · intro hdec
    exact ⟨decidable_implies_recognizable M L hdec,
           decidable_implies_recognizable M (Compl L) (decidable_compl M L hdec)⟩
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    refine ⟨M.dovetail m₁ m₂, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      have h1 : M.eval m₁ x = some true := (hm₁ x).mp hx
      have h2 : M.eval m₂ x ≠ some true := fun hc => ((hm₂ x).mpr hc) hx
      exact (M.dovetail_spec m₁ m₂ x).1 h1 h2
    · intro hnx
      have h2 : M.eval m₂ x = some true := (hm₂ x).mp hnx
      have h1 : M.eval m₁ x ≠ some true := fun hc => hnx ((hm₁ x).mpr hc)
      exact (M.dovetail_spec m₁ m₂ x).2 h2 h1

/-- Turing's Theorem (1936): The Halting Problem is undecidable. -/
theorem halting_undecidable (M : ComputabilityModel) :
    ¬ DecidableLang M (HaltLang M) := by
  rintro ⟨H, hH⟩
  let β := M.diagonalize H
  have hspec := M.diagonalize_spec H β
  by_cases hhalt : (M.eval β β).isSome
  · have hin : HaltLang M (M.pair β β) := ⟨β, β, rfl, hhalt⟩
    have hHtrue : M.eval H (M.pair β β) = some true := (hH (M.pair β β)).1 hin
    have hnone : M.eval β β = none := hspec.1 hHtrue
    rw [hnone] at hhalt
    cases hhalt
  · have hnotin : ¬ HaltLang M (M.pair β β) := by
      rintro ⟨α, x, heq, hsome⟩
      obtain ⟨hα, hx⟩ := M.pair_inj heq
      subst hα
      subst hx
      exact hhalt hsome
    have hHfalse : M.eval H (M.pair β β) = some false := (hH (M.pair β β)).2 hnotin
    have hsome : M.eval β β = some true := hspec.2 hHfalse
    rw [hsome] at hhalt
    exact hhalt rfl

/-- Corollary: Since `HALT` is Turing-recognizable (via a universal simulator),
    its complement `HALTᶜ` is not Turing-recognizable; hence recognizable languages
    are not closed under complement, and `Decidable ⊊ Recognizable`. -/
theorem halt_compl_not_recognizable (M : ComputabilityModel)
    (hrec : RecognizableLang M (HaltLang M)) :
    ¬ RecognizableLang M (Compl (HaltLang M)) := by
  intro hcorec
  have hdec : DecidableLang M (HaltLang M) :=
    (decidable_iff_recognizable_and_co_recognizable M (HaltLang M)).mpr ⟨hrec, hcorec⟩
  exact halting_undecidable M hdec

#print axioms cantor_no_surjection
#print axioms decidable_iff_recognizable_and_co_recognizable
#print axioms halting_undecidable
#print axioms halt_compl_not_recognizable

end ComplexityTheory.Halting
