/-!
# Theorem 13: Karchmer–Wigderson Games (Formula Depth Equals Communication Complexity)

This file formalizes the Karchmer–Wigderson Theorem (1988):
For any non-constant Boolean function `f : (Fin n → Bool) → Bool`, the minimum
depth of a De Morgan formula (equivalently, fan-in-2 Boolean circuit) computing `f`
is **exactly equal** to the deterministic two-party communication complexity of the
Karchmer–Wigderson relation `KW_f`:
- Alice receives `x` with `f x = true`,
- Bob receives `y` with `f y = false`,
- Their goal is to output a coordinate `i : Fin n` such that `x i ≠ y i`.

We prove both directions constructively:
1. `formula_to_kwProtocol`: every De Morgan formula `F` computing `f` yields a
   KW protocol `P` solving `KW_f` with `P.depth ≤ F.depth`.
2. `kwProtocol_to_formula`: every KW protocol `P` solving `KW_f` yields a
   De Morgan formula `F` computing `f` with `F.depth ≤ P.depth`.
3. `karchmer_wigderson_theorem`: exact depth equality for all `d : Nat`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.KarchmerWigderson

/-! ### Part 1: De Morgan Formulas -/

/-- A De Morgan Boolean formula over `n` variables `Fin n` (leaves are literals,
    internal nodes are fan-in-2 `∧` and `∨` gates). -/
inductive DMFormula (n : Nat) where
  | pos (i : Fin n) : DMFormula n
  | neg (i : Fin n) : DMFormula n
  | and (l r : DMFormula n) : DMFormula n
  | or (l r : DMFormula n) : DMFormula n
deriving DecidableEq, Repr

/-- Evaluation of a De Morgan formula on input `x : Fin n → Bool`. -/
def DMFormula.eval {n : Nat} (x : Fin n → Bool) : DMFormula n → Bool
  | .pos i => x i
  | .neg i => !(x i)
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

/-- Depth of a De Morgan formula (longest root-to-leaf path). -/
def DMFormula.depth {n : Nat} : DMFormula n → Nat
  | .pos _ => 0
  | .neg _ => 0
  | .and l r => 1 + max l.depth r.depth
  | .or l r => 1 + max l.depth r.depth

/-- Formula `F` computes `f` if `F.eval x = f x` for all `x`. -/
def ComputesFormula {n : Nat} (F : DMFormula n) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, F.eval x = f x

/-! ### Part 2: Karchmer–Wigderson Communication Protocols -/

/-- A deterministic two-party communication protocol outputting an index `i : Fin n`. -/
inductive KWProtocol (n : Nat) where
  | leaf (i : Fin n) : KWProtocol n
  | alice (bit : (Fin n → Bool) → Bool) (onFalse onTrue : KWProtocol n) : KWProtocol n
  | bob (bit : (Fin n → Bool) → Bool) (onFalse onTrue : KWProtocol n) : KWProtocol n

/-- Output coordinate of protocol `P` on `(x, y)`. -/
def KWProtocol.eval {n : Nat} : KWProtocol n → (Fin n → Bool) → (Fin n → Bool) → Fin n
  | .leaf i, _, _ => i
  | .alice bit l r, x, y => if bit x then r.eval x y else l.eval x y
  | .bob bit l r, x, y => if bit y then r.eval x y else l.eval x y

/-- Worst-case communication depth of protocol `P`. -/
def KWProtocol.depth {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 0
  | .alice _ l r => 1 + max l.depth r.depth
  | .bob _ l r => 1 + max l.depth r.depth

/-- Protocol `P` solves the KW game on sets `A, B ⊆ {0, 1}^n` if for every
    `x ∈ A` and `y ∈ B`, the output coordinate `i = P.eval x y` satisfies `x i ≠ y i`. -/
def SolvesOn {n : Nat} (P : KWProtocol n)
    (A B : (Fin n → Bool) → Prop) : Prop :=
  ∀ x y, A x → B y → x (P.eval x y) ≠ y (P.eval x y)

/-- Protocol `P` solves the Karchmer–Wigderson relation `KW_f`. -/
def SolvesKW {n : Nat} (P : KWProtocol n) (f : (Fin n → Bool) → Bool) : Prop :=
  SolvesOn P (fun x => f x = true) (fun y => f y = false)

/-! ### Part 3: Direction 1 — Formula to KW Protocol (`depth P ≤ depth F`) -/

/-- Compile a De Morgan formula `F` directly into a KW protocol:
    - at `F = l ∨ r`: Alice checks `l.eval x` and routes to a true child;
    - at `F = l ∧ r`: Bob checks `l.eval y` and routes to a false child;
    - at a literal `pos i` / `neg i`: output `i`. -/
def formulaToProtocol {n : Nat} : DMFormula n → KWProtocol n
  | .pos i => .leaf i
  | .neg i => .leaf i
  | .or l r => .alice (fun x => l.eval x) (formulaToProtocol r) (formulaToProtocol l)
  | .and l r => .bob (fun y => l.eval y) (formulaToProtocol l) (formulaToProtocol r)

theorem formulaToProtocol_depth {n : Nat} (F : DMFormula n) :
    (formulaToProtocol F).depth = F.depth := by
  induction F with
  | pos _ => rfl
  | neg _ => rfl
  | or l r ihl ihr =>
    simp only [formulaToProtocol, KWProtocol.depth, DMFormula.depth, ihl, ihr, Nat.max_comm]
  | and l r ihl ihr =>
    simp only [formulaToProtocol, KWProtocol.depth, DMFormula.depth, ihl, ihr]

theorem formulaToProtocol_solves {n : Nat} (F : DMFormula n) :
    SolvesOn (formulaToProtocol F) (fun x => F.eval x = true) (fun y => F.eval y = false) := by
  induction F with
  | pos i =>
    intro x y hx hy
    simp only [formulaToProtocol, KWProtocol.eval]
    simp only [DMFormula.eval] at hx hy
    rw [hx, hy]
    decide
  | neg i =>
    intro x y hx hy
    simp only [formulaToProtocol, KWProtocol.eval]
    simp only [DMFormula.eval, Bool.not_eq_true', Bool.not_eq_false'] at hx hy
    rw [hx, hy]
    decide
  | or l r ihl ihr =>
    intro x y hx hy
    simp only [DMFormula.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
    simp only [formulaToProtocol, KWProtocol.eval]
    cases hlx : l.eval x with
    | true =>
      simp only [↓reduceIte]
      exact ihl x y hlx hy.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrx : r.eval x = true := by
        cases hx with
        | inl h => rw [hlx] at h; cases h
        | inr h => exact h
      exact ihr x y hrx hy.2
  | and l r ihl ihr =>
    intro x y hx hy
    simp only [DMFormula.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
    simp only [formulaToProtocol, KWProtocol.eval]
    cases hly : l.eval y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihl x y hx.1 hly
    | true =>
      simp only [↓reduceIte]
      have hry : r.eval y = false := by
        cases hy with
        | inl h => rw [hly] at h; cases h
        | inr h => exact h
      exact ihr x y hx.2 hry

/-- Direction 1: Every De Morgan formula `F` computing `f` yields a KW protocol
    solving `KW_f` with the exact same depth. -/
theorem formula_to_kwProtocol {n : Nat} (f : (Fin n → Bool) → Bool) (F : DMFormula n)
    (hcomp : ComputesFormula F f) :
    ∃ P : KWProtocol n, SolvesKW P f ∧ P.depth ≤ F.depth := by
  refine ⟨formulaToProtocol F, ?_, Nat.le_of_eq (formulaToProtocol_depth F)⟩
  intro x y hx hy
  exact formulaToProtocol_solves F x y ((hcomp x).trans hx) ((hcomp y).trans hy)

/-! ### Part 4: Direction 2 — KW Protocol to Formula (`depth F ≤ depth P`) -/

/-- Formula `F` separates `A` from `B` if `F` evaluates to `true` on `A` and `false` on `B`. -/
def Separates {n : Nat} (F : DMFormula n) (A B : (Fin n → Bool) → Prop) : Prop :=
  (∀ x, A x → F.eval x = true) ∧ (∀ y, B y → F.eval y = false)

/-- Inductive extraction of a separating De Morgan formula from a KW protocol
    whenever both `A` and `B` are nonempty (using an explicit dummy literal only
    for empty branches, which are bypassed without increasing depth!). -/
theorem kwProtocol_to_separating_formula {n : Nat} (P : KWProtocol n) :
    ∀ (A B : (Fin n → Bool) → Prop),
      (∃ x, A x) → (∃ y, B y) → SolvesOn P A B →
      ∃ F : DMFormula n, Separates F A B ∧ F.depth ≤ P.depth := by
  induction P with
  | leaf i =>
    intro A B ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hsol
    cases hx0i : x₀ i with
    | true =>
      -- Every `y ∈ B` must have `y i = false`, hence every `x ∈ A` must have `x i = true`!
      refine ⟨DMFormula.pos i, ⟨?_, ?_⟩, Nat.le_refl 0⟩
      · intro x hx
        have h1 : x₀ i ≠ y₀ i := hsol x₀ y₀ hx₀ hy₀
        have hy0i : y₀ i = false := by cases hy : y₀ i <;> simp_all
        have h2 : x i ≠ y₀ i := hsol x y₀ hx hy₀
        simp only [DMFormula.eval]
        cases hxi : x i <;> simp_all
      · intro y hy
        have h1 : x₀ i ≠ y i := hsol x₀ y hx₀ hy
        simp only [DMFormula.eval]
        cases hyi : y i <;> simp_all
    | false =>
      -- Symmetrically, `neg i` separates `A` from `B`.
      refine ⟨DMFormula.neg i, ⟨?_, ?_⟩, Nat.le_refl 0⟩
      · intro x hx
        have h1 : x₀ i ≠ y₀ i := hsol x₀ y₀ hx₀ hy₀
        have hy0i : y₀ i = true := by cases hy : y₀ i <;> simp_all
        have h2 : x i ≠ y₀ i := hsol x y₀ hx hy₀
        simp only [DMFormula.eval]
        cases hxi : x i <;> simp_all
      · intro y hy
        have h1 : x₀ i ≠ y i := hsol x₀ y hx₀ hy
        simp only [DMFormula.eval]
        cases hyi : y i <;> simp_all
  | alice bit l r ihl ihr =>
    intro A B hA hB hsol
    let A₀ : (Fin n → Bool) → Prop := fun x => A x ∧ bit x = false
    let A₁ : (Fin n → Bool) → Prop := fun x => A x ∧ bit x = true
    have hsol₀ : SolvesOn l A₀ B := by
      intro x y ⟨hx, hbx⟩ hy
      have h := hsol x y hx hy
      simp only [KWProtocol.eval, hbx, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hsol₁ : SolvesOn r A₁ B := by
      intro x y ⟨hx, hbx⟩ hy
      have h := hsol x y hx hy
      simp only [KWProtocol.eval, hbx, ↓reduceIte] at h
      exact h
    by_cases hA₀ : ∃ x, A₀ x
    · by_cases hA₁ : ∃ x, A₁ x
      · obtain ⟨F₀, hsep₀, hd₀⟩ := ihl A₀ B hA₀ hB hsol₀
        obtain ⟨F₁, hsep₁, hd₁⟩ := ihr A₁ B hA₁ hB hsol₁
        refine ⟨DMFormula.or F₀ F₁, ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [DMFormula.eval, Bool.or_eq_true]
          cases hbx : bit x with
          | false => exact Or.inl (hsep₀.1 x ⟨hx, hbx⟩)
          | true => exact Or.inr (hsep₁.1 x ⟨hx, hbx⟩)
        · intro y hy
          simp only [DMFormula.eval, Bool.or_eq_false_iff]
          exact ⟨hsep₀.2 y hy, hsep₁.2 y hy⟩
        · simp only [DMFormula.depth, KWProtocol.depth]
          omega
      · -- `A₁` is empty, so `A ⊆ A₀` and `F₀` alone already separates `A` from `B`!
        obtain ⟨F₀, hsep₀, hd₀⟩ := ihl A₀ B hA₀ hB hsol₀
        refine ⟨F₀, ⟨?_, hsep₀.2⟩, ?_⟩
        · intro x hx
          cases hbx : bit x with
          | false => exact hsep₀.1 x ⟨hx, hbx⟩
          | true => exact False.elim (hA₁ ⟨x, hx, hbx⟩)
        · simp only [KWProtocol.depth]
          omega
    · -- `A₀` is empty, so `A ⊆ A₁` (which is nonempty since `A` is nonempty).
      have hA₁ : ∃ x, A₁ x := by
        obtain ⟨x, hx⟩ := hA
        cases hbx : bit x with
        | false => exact False.elim (hA₀ ⟨x, hx, hbx⟩)
        | true => exact ⟨x, hx, hbx⟩
      obtain ⟨F₁, hsep₁, hd₁⟩ := ihr A₁ B hA₁ hB hsol₁
      refine ⟨F₁, ⟨?_, hsep₁.2⟩, ?_⟩
      · intro x hx
        cases hbx : bit x with
        | false => exact False.elim (hA₀ ⟨x, hx, hbx⟩)
        | true => exact hsep₁.1 x ⟨hx, hbx⟩
      · simp only [KWProtocol.depth]
        omega
  | bob bit l r ihl ihr =>
    intro A B hA hB hsol
    let B₀ : (Fin n → Bool) → Prop := fun y => B y ∧ bit y = false
    let B₁ : (Fin n → Bool) → Prop := fun y => B y ∧ bit y = true
    have hsol₀ : SolvesOn l A B₀ := by
      intro x y hx ⟨hy, hby⟩
      have h := hsol x y hx hy
      simp only [KWProtocol.eval, hby, Bool.false_eq_true, ↓reduceIte] at h
      exact h
    have hsol₁ : SolvesOn r A B₁ := by
      intro x y hx ⟨hy, hby⟩
      have h := hsol x y hx hy
      simp only [KWProtocol.eval, hby, ↓reduceIte] at h
      exact h
    by_cases hB₀ : ∃ y, B₀ y
    · by_cases hB₁ : ∃ y, B₁ y
      · obtain ⟨F₀, hsep₀, hd₀⟩ := ihl A B₀ hA hB₀ hsol₀
        obtain ⟨F₁, hsep₁, hd₁⟩ := ihr A B₁ hA hB₁ hsol₁
        refine ⟨DMFormula.and F₀ F₁, ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          simp only [DMFormula.eval, Bool.and_eq_true]
          exact ⟨hsep₀.1 x hx, hsep₁.1 x hx⟩
        · intro y hy
          simp only [DMFormula.eval, Bool.and_eq_false_iff]
          cases hby : bit y with
          | false => exact Or.inl (hsep₀.2 y ⟨hy, hby⟩)
          | true => exact Or.inr (hsep₁.2 y ⟨hy, hby⟩)
        · simp only [DMFormula.depth, KWProtocol.depth]
          omega
      · obtain ⟨F₀, hsep₀, hd₀⟩ := ihl A B₀ hA hB₀ hsol₀
        refine ⟨F₀, ⟨hsep₀.1, ?_⟩, ?_⟩
        · intro y hy
          cases hby : bit y with
          | false => exact hsep₀.2 y ⟨hy, hby⟩
          | true => exact False.elim (hB₁ ⟨y, hy, hby⟩)
        · simp only [KWProtocol.depth]
          omega
    · have hB₁ : ∃ y, B₁ y := by
        obtain ⟨y, hy⟩ := hB
        cases hby : bit y with
        | false => exact False.elim (hB₀ ⟨y, hy, hby⟩)
        | true => exact ⟨y, hy, hby⟩
      obtain ⟨F₁, hsep₁, hd₁⟩ := ihr A B₁ hA hB₁ hsol₁
      refine ⟨F₁, ⟨hsep₁.1, ?_⟩, ?_⟩
      · intro y hy
        cases hby : bit y with
        | false => exact False.elim (hB₀ ⟨y, hy, hby⟩)
        | true => exact hsep₁.2 y ⟨hy, hby⟩
      · simp only [KWProtocol.depth]
        omega

/-- Direction 2: Every KW protocol solving `KW_f` for a non-constant Boolean function `f`
    yields a De Morgan formula `F` computing `f` with `F.depth ≤ P.depth`. -/
theorem kwProtocol_to_formula {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false)
    (P : KWProtocol n) (hsol : SolvesKW P f) :
    ∃ F : DMFormula n, ComputesFormula F f ∧ F.depth ≤ P.depth := by
  obtain ⟨F, hsep, hdepth⟩ :=
    kwProtocol_to_separating_formula P (fun x => f x = true) (fun y => f y = false) h1 h0 hsol
  refine ⟨F, fun x => ?_, hdepth⟩
  cases hfx : f x with
  | true => exact hsep.1 x hfx
  | false => exact hsep.2 x hfx

/-- **Karchmer–Wigderson Theorem (1988)**:
    For every non-constant Boolean function `f : (Fin n → Bool) → Bool` and every depth `d`,
    `f` is computed by a De Morgan formula of depth `≤ d` if and only if the Karchmer–Wigderson
    relation `KW_f` is solved by a deterministic communication protocol of depth `≤ d`. -/
theorem karchmer_wigderson_theorem {n : Nat} (f : (Fin n → Bool) → Bool)
    (h1 : ∃ x, f x = true) (h0 : ∃ y, f y = false) (d : Nat) :
    (∃ F : DMFormula n, ComputesFormula F f ∧ F.depth ≤ d) ↔
    (∃ P : KWProtocol n, SolvesKW P f ∧ P.depth ≤ d) := by
  constructor
  · rintro ⟨F, hcomp, hd⟩
    obtain ⟨P, hsol, hle⟩ := formula_to_kwProtocol f F hcomp
    exact ⟨P, hsol, Nat.le_trans hle hd⟩
  · rintro ⟨P, hsol, hd⟩
    obtain ⟨F, hcomp, hle⟩ := kwProtocol_to_formula f h1 h0 P hsol
    exact ⟨F, hcomp, Nat.le_trans hle hd⟩

#print axioms formula_to_kwProtocol
#print axioms kwProtocol_to_formula
#print axioms karchmer_wigderson_theorem

end ComplexityTheory.KarchmerWigderson
