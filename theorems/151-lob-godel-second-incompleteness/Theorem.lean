/-!
# Theorem 151: Löb's Theorem & Gödel's Second Incompleteness Theorem

In 1931, Kurt Gödel proved that no sufficiently strong, consistent, recursively
axiomatizable formal system can prove its own consistency. In 1955, Martin Löb
generalized this to Löb's Theorem: if a formal system satisfying the
Hilbert–Bernays–Löb (HBL) derivability conditions proves `□P → P`, then it
already proves `P`.

We formalize an abstract HBL provability logic with a diagonal fixed-point
operator and prove:
1. `lob_theorem`: `Prov (□P → P) → Prov P`.
2. `godel_second_incompleteness`: If `¬ Prov ⊥` (consistency), then
   `¬ Prov (□⊥ → ⊥)` (unprovability of consistency).
3. `henkin_sentence_provable`: Any Henkin sentence `H ↔ □H` is provable.

All proofs are 100% constructive and use zero Lean axioms.
-/

namespace ComplexityTheory.LobGodelSecond

/-- An abstract formal system satisfying the Hilbert–Bernays–Löb (HBL)
    derivability conditions and admitting diagonal fixed points. -/
structure HBLSystem where
  Form : Type
  imp : Form → Form → Form
  bot : Form
  box : Form → Form
  Prov : Form → Prop
  /-- Modus ponens. -/
  mp : ∀ {A B}, Prov (imp A B) → Prov A → Prov B
  /-- Propositional tautology: implication transitivity. -/
  imp_trans : ∀ {A B C}, Prov (imp A B) → Prov (imp B C) → Prov (imp A C)
  /-- Propositional tautology: contraction `(A → (A → B)) → (A → B)`. -/
  imp_contract : ∀ {A B}, Prov (imp A (imp A B)) → Prov (imp A B)
  /-- Propositional tautology: `A → (B → C)` from `A → B` and `B → (B → C)` via `K`/`S`. -/
  imp_k_rule : ∀ {A B C}, Prov (imp A (imp B C)) → Prov (imp (imp A B) (imp A C))
  /-- HBL1 (Necessitation): if `⊢ A` then `⊢ □A`. -/
  hbl1 : ∀ {A}, Prov A → Prov (box A)
  /-- HBL2 (Distribution / Axiom K): `⊢ □(A → B) → (□A → □B)`. -/
  hbl2 : ∀ A B, Prov (imp (box (imp A B)) (imp (box A) (box B)))
  /-- HBL3 (Internalized Necessitation / Axiom 4): `⊢ □A → □□A`. -/
  hbl3 : ∀ A, Prov (imp (box A) (box (box A)))
  /-- Diagonal fixed-point lemma for Löb sentences: for every `P`, there is `L`
      such that `⊢ L → (□L → P)` and `⊢ (□L → P) → L`. -/
  lob_diag : ∀ P, ∃ L,
    Prov (imp L (imp (box L) P)) ∧ Prov (imp (imp (box L) P) L)

/-- Derived monotonicity rule for `□`: if `⊢ A → B` then `⊢ □A → □B`. -/
theorem box_mono (S : HBLSystem) {A B : S.Form} (h : S.Prov (S.imp A B)) :
    S.Prov (S.imp (S.box A) (S.box B)) :=
  S.mp (S.hbl2 A B) (S.hbl1 h)

/-- **Löb's Theorem** (Löb 1955):
    In any formal system satisfying the Hilbert–Bernays–Löb derivability
    conditions and diagonalization, if `⊢ □P → P` then `⊢ P`. -/
theorem lob_theorem (S : HBLSystem) (P : S.Form)
    (h : S.Prov (S.imp (S.box P) P)) : S.Prov P := by
  obtain ⟨L, hL_fwd, hL_bwd⟩ := S.lob_diag P
  -- Step 1: ⊢ □L → □(□L → P)
  have h1 : S.Prov (S.imp (S.box L) (S.box (S.imp (S.box L) P))) :=
    box_mono S hL_fwd
  -- Step 2: ⊢ □L → (□□L → □P)
  have h2 : S.Prov (S.imp (S.box L) (S.imp (S.box (S.box L)) (S.box P))) :=
    S.imp_trans h1 (S.hbl2 (S.box L) P)
  -- Step 3: ⊢ (□L → □□L) → (□L → □P)
  have h3 : S.Prov (S.imp (S.imp (S.box L) (S.box (S.box L))) (S.imp (S.box L) (S.box P))) :=
    S.imp_k_rule h2
  -- Step 4: ⊢ □L → □P (using HBL3: ⊢ □L → □□L)
  have h4 : S.Prov (S.imp (S.box L) (S.box P)) :=
    S.mp h3 (S.hbl3 L)
  -- Step 5: ⊢ □L → P (composing with ⊢ □P → P)
  have h5 : S.Prov (S.imp (S.box L) P) :=
    S.imp_trans h4 h
  -- Step 6: ⊢ L (using ⊢ (□L → P) → L)
  have h6 : S.Prov L :=
    S.mp hL_bwd h5
  -- Step 7: ⊢ □L (using HBL1)
  have h7 : S.Prov (S.box L) :=
    S.hbl1 h6
  -- Step 8: ⊢ P (modus ponens with ⊢ □L → P)
  exact S.mp h5 h7

/-- The formalized consistency sentence `Con(S) := □⊥ → ⊥`. -/
def HBLSystem.Con (S : HBLSystem) : S.Form :=
  S.imp (S.box S.bot) S.bot

/-- **Gödel's Second Incompleteness Theorem** (Gödel 1931):
    No consistent formal system satisfying the Hilbert–Bernays–Löb conditions
    can prove its own consistency sentence `Con(S) = (□⊥ → ⊥)`. -/
theorem godel_second_incompleteness (S : HBLSystem)
    (hCons : ¬ S.Prov S.bot) : ¬ S.Prov S.Con := by
  intro hProvCon
  exact hCons (lob_theorem S S.bot hProvCon)

/-- **Henkin's Problem Corollary** (Löb 1955):
    Any Henkin sentence `H` satisfying `⊢ □H → H` is provable in `S`. -/
theorem henkin_sentence_provable (S : HBLSystem) (H : S.Form)
    (hHenkin : S.Prov (S.imp (S.box H) H)) : S.Prov H :=
  lob_theorem S H hHenkin

#print axioms lob_theorem
#print axioms godel_second_incompleteness
#print axioms henkin_sentence_provable

end ComplexityTheory.LobGodelSecond
