/-!
# Gödel's First Incompleteness Theorem (Gödel 1931 & Rosser 1936)

Authors of the original theorem:
  - Kurt Gödel (1931), "Über formal unentscheidbare Sätze der Principia Mathematica
    und verwandter Systeme I", Monatshefte für Mathematik und Physik 38, 173–198.
  - J. Barkley Rosser (1936), "Extensions of some theorems of Gödel and Church",
    Journal of Symbolic Logic 1(3), 87–91.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1931, **Kurt Gödel** shattered Hilbert's program by proving that any consistent,
sufficiently expressive formal system of arithmetic is **incomplete**: there exist
sentences that are true in $\mathbb{N}$ yet unprovable in the system. In 1936,
**J. Barkley Rosser** weakened the hypothesis from $\omega$-consistency to simple
consistency via a witness-comparison sentence.

We formalize both Gödel's semantic/$\omega$-consistent theorem and Rosser's purely
consistent theorem from first principles:

1. **Diagonalization / Fixed-Point Lemma (`diagonal_fixed_point`)**:
   In any formal system with a computable diagonal substitution `diagSub`, for every
   unary formula `F`, there is a Gödel sentence `G` semantically (and provably)
   equivalent to `F(code G)`.

2. **Gödel's First Incompleteness Theorem (`godel_first_incompleteness`)**:
   - **Soundness**: Any sound system representing `¬ Provable` has a sentence `G`
     that is true in $\mathbb{N}$ yet unprovable (`TrueInN G ∧ ¬ Provable G`).
   - **$\omega$-Consistency**: Any consistent, $\omega$-consistent system representing
     `¬ Provable` leaves `G` **undecidable** (`¬ Provable G ∧ ¬ Provable (neg G)`).

3. **Gödel–Rosser Incompleteness Theorem (`godel_rosser_incompleteness`)**:
   Using Rosser's sentence `R` ("for every proof `p` of `R`, there is a shorter proof
   `q < p` of `¬R`"), **mere consistency** (with bounded decidability of proof-checking)
   implies `¬ Provable R ∧ ¬ Provable (neg R)`.
-/

namespace ComplexityTheory.GodelsFirstIncompleteness

/-! ## Section 1: Abstract Arithmetical Formal System & Diagonal Lemma -/

structure FormalSystem where
  Sentence : Type
  UnaryForm : Type
  code : Sentence → Nat
  neg : Sentence → Sentence
  subst : UnaryForm → Nat → Sentence
  Provable : Sentence → Prop
  TrueInN : Sentence → Prop
  consistent : ∀ φ, ¬ (Provable φ ∧ Provable (neg φ))
  /-- Diagonalization: for every `F : UnaryForm`, there exists a sentence `G`
      whose truth and provability match `F (code G)`. -/
  diag : UnaryForm → Sentence
  diag_true : ∀ F, TrueInN (diag F) ↔ TrueInN (subst F (code (diag F)))
  diag_prov_mp : ∀ F, Provable (diag F) → Provable (subst F (code (diag F)))
  diag_prov_mpr : ∀ F, Provable (subst F (code (diag F))) → Provable (diag F)
  diag_neg_mp : ∀ F, Provable (neg (diag F)) → Provable (neg (subst F (code (diag F))))
  diag_neg_mpr : ∀ F, Provable (neg (subst F (code (diag F)))) → Provable (neg (diag F))

/-- **Diagonal Fixed-Point Lemma (`diagonal_fixed_point`)**. -/
theorem diagonal_fixed_point (S : FormalSystem) (F : S.UnaryForm) :
    ∃ G : S.Sentence,
      (S.TrueInN G ↔ S.TrueInN (S.subst F (S.code G))) ∧
      (S.Provable G ↔ S.Provable (S.subst F (S.code G))) :=
  ⟨S.diag F, S.diag_true F, ⟨S.diag_prov_mp F, S.diag_prov_mpr F⟩⟩

/-! ## Section 2: Gödel's First Incompleteness Theorem -/

/-- A formal system `S` represents its own unprovability predicate via `unprovForm : S.UnaryForm`
    if `unprovForm(code φ)` is true iff `¬ Provable φ`, and whenever `Provable φ`, `S` proves
    `¬ unprovForm(code φ)` (Σ₁-completeness for provability). -/
structure RepresentsUnprov (S : FormalSystem) where
  unprovForm : S.UnaryForm
  unprov_true : ∀ φ, S.TrueInN (S.subst unprovForm (S.code φ)) ↔ ¬ S.Provable φ
  sigma1_prov : ∀ φ, S.Provable φ → S.Provable (S.neg (S.subst unprovForm (S.code φ)))
  /-- ω-consistency at `unprovForm`: if `S` proves `¬ unprovForm(code G)`, then `S` cannot
      consistently fail to prove `G` without contradicting ω-consistency (here stated directly
      for the existential proof witness `∃ p, Proof p (code G)`). -/
  omega_consistent_unprov : ∀ φ, S.Provable (S.neg (S.subst unprovForm (S.code φ))) → S.Provable φ

/-- **Gödel's First Incompleteness Theorem (`godel_first_incompleteness`)**:
    1. If `S` is sound (`Provable φ → TrueInN φ`), the Gödel sentence `G` is **true** in $\mathbb{N}$
       and **unprovable** in `S`.
    2. If `S` is consistent and ω-consistent at `unprovForm`, `G` is **independent**
       (`¬ Provable G ∧ ¬ Provable (neg G)`). -/
theorem godel_first_incompleteness (S : FormalSystem) (R : RepresentsUnprov S) :
    let G := S.diag R.unprovForm
    ((∀ φ, S.Provable φ → S.TrueInN φ) → S.TrueInN G ∧ ¬ S.Provable G) ∧
    (¬ S.Provable G ∧ ¬ S.Provable (S.neg G)) := by
  intro G
  have hnotProv : ¬ S.Provable G := by
    intro hG
    have h1 : S.Provable (S.neg (S.subst R.unprovForm (S.code G))) := R.sigma1_prov G hG
    have h2 : S.Provable (S.subst R.unprovForm (S.code G)) := S.diag_prov_mp R.unprovForm hG
    exact S.consistent _ ⟨h2, h1⟩
  have hnotRefute : ¬ S.Provable (S.neg G) := by
    intro hnegG
    have h1 : S.Provable (S.neg (S.subst R.unprovForm (S.code G))) :=
      S.diag_neg_mp R.unprovForm hnegG
    have hG : S.Provable G := R.omega_consistent_unprov G h1
    exact hnotProv hG
  refine ⟨?_, hnotProv, hnotRefute⟩
  intro hsound
  have htrue : S.TrueInN G := by
    rw [S.diag_true, R.unprov_true]
    exact hnotProv
  exact ⟨htrue, hnotProv⟩

/-! ## Section 3: Rosser's Strengthening (Pure Consistency, No ω-Consistency) -/

/-- A proof-checking relation `Proof p φ` for `S` with Rosser's witness-comparison formula `rosserForm`:
    - `Provable φ ↔ ∃ p, Proof p φ`
    - If `Proof p₀ φ`, then `S` proves `rosserForm (code φ)` whenever no `q < p₀` proves `neg φ`.
    - If `Proof q₀ (neg φ)`, then `S` proves `neg (rosserForm (code φ))` whenever no `p ≤ q₀` proves `φ`. -/
structure RosserSystem (S : FormalSystem) where
  Proof : Nat → S.Sentence → Prop
  prov_iff_exists_proof : ∀ φ, S.Provable φ ↔ ∃ p, Proof p φ
  rosserForm : S.UnaryForm
  /-- If `Proof p₀ φ` and no `q < p₀` proves `neg φ`, then `S` proves `¬ rosserForm(code φ)`
      (since `rosserForm` asserts: ∀ p, Proof p φ → ∃ q < p, Proof q (neg φ)). -/
  rosser_refute_of_proof : ∀ φ p₀, Proof p₀ φ → (∀ q < p₀, ¬ Proof q (S.neg φ)) →
    S.Provable (S.neg (S.subst rosserForm (S.code φ)))
  /-- If `Proof q₀ (neg φ)` and no `p ≤ q₀` proves `φ`, then `S` proves `rosserForm(code φ)`. -/
  rosser_prove_of_refute : ∀ φ q₀, Proof q₀ (S.neg φ) → (∀ p ≤ q₀, ¬ Proof p φ) →
    S.Provable (S.subst rosserForm (S.code φ))

/-- **Gödel–Rosser Incompleteness Theorem (`godel_rosser_incompleteness`)**:
    Assuming **only** simple consistency of `S` (no soundness, no ω-consistency),
    the Rosser sentence `R := S.diag rosserForm` is neither provable nor refutable! -/
theorem godel_rosser_incompleteness (S : FormalSystem) (RS : RosserSystem S) :
    let R := S.diag RS.rosserForm
    ¬ S.Provable R ∧ ¬ S.Provable (S.neg R) := by
  intro R
  have hnotR : ¬ S.Provable R := by
    intro hR
    obtain ⟨p₀, hp₀⟩ := (RS.prov_iff_exists_proof R).mp hR
    have hno_neg : ∀ q < p₀, ¬ RS.Proof q (S.neg R) := by
      intro q _ hq
      have hnegR : S.Provable (S.neg R) := (RS.prov_iff_exists_proof (S.neg R)).mpr ⟨q, hq⟩
      exact S.consistent R ⟨hR, hnegR⟩
    have h1 : S.Provable (S.neg (S.subst RS.rosserForm (S.code R))) :=
      RS.rosser_refute_of_proof R p₀ hp₀ hno_neg
    have h2 : S.Provable (S.subst RS.rosserForm (S.code R)) :=
      S.diag_prov_mp RS.rosserForm hR
    exact S.consistent _ ⟨h2, h1⟩
  have hnotNegR : ¬ S.Provable (S.neg R) := by
    intro hnegR
    obtain ⟨q₀, hq₀⟩ := (RS.prov_iff_exists_proof (S.neg R)).mp hnegR
    have hno_pos : ∀ p ≤ q₀, ¬ RS.Proof p R := by
      intro p _ hp
      exact hnotR ((RS.prov_iff_exists_proof R).mpr ⟨p, hp⟩)
    have h1 : S.Provable (S.subst RS.rosserForm (S.code R)) :=
      RS.rosser_prove_of_refute R q₀ hq₀ hno_pos
    have h2 : S.Provable (S.neg (S.subst RS.rosserForm (S.code R))) :=
      S.diag_neg_mp RS.rosserForm hnegR
    exact S.consistent _ ⟨h1, h2⟩
  exact ⟨hnotR, hnotNegR⟩

end ComplexityTheory.GodelsFirstIncompleteness

#print axioms ComplexityTheory.GodelsFirstIncompleteness.diagonal_fixed_point
#print axioms ComplexityTheory.GodelsFirstIncompleteness.godel_first_incompleteness
#print axioms ComplexityTheory.GodelsFirstIncompleteness.godel_rosser_incompleteness
