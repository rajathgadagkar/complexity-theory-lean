/-!
# Theorem 3: Vertex Cover–Independent Set Duality and SAT ≤_p INDSET / VERTEXCOVER

This file formalizes Karp's classic NP-completeness reductions (Karp 1972):
1. Vertex Cover–Independent Set Duality (`isVertexCover_iff_compl_isIndependentSet`
   and `vertexCover_le_iff_independentSet_ge`): `S ⊆ V` is a vertex cover iff
   `V \ S` is an independent set, so `G` has a vertex cover of size `≤ k` iff
   `G` has an independent set of size `≥ |V| - k`.
2. Conflict-graph construction `G_φ` for any CNF formula `φ` with `m` clauses
   and `N` total literal occurrences.
3. `SAT ≤_p INDSET` (`sat_iff_indset`): `φ` is satisfiable iff `G_φ` has an
   independent set of size at least `m`.
4. `SAT ≤_p VERTEXCOVER` (`sat_iff_vertexCover`): for nonempty-clause CNF
   formulas, `φ` is satisfiable iff `G_φ` has a vertex cover of size at most `N - m`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.KarpReductions

/-! ### Part 1: Finite Subset Cardinality & Undirected Graph Duality -/

/-- An undirected simple graph on vertex set `Fin N`. -/
structure UGraph (N : Nat) where
  adj : Fin N → Fin N → Prop
  symm : ∀ {u v}, adj u v → adj v u
  loopless : ∀ u, ¬ adj u u

/-- Complement of a Boolean-valued subset `S : Fin N → Bool`. -/
def compl {N : Nat} (S : Fin N → Bool) : Fin N → Bool :=
  fun v => !(S v)

@[simp] theorem compl_compl {N : Nat} (S : Fin N → Bool) :
    compl (compl S) = S := by
  funext v
  simp [compl]

/-- Cardinality of a subset `S : Fin N → Bool` restricted to `{0, ..., k - 1}`. -/
def cardAux {N : Nat} (S : Fin N → Bool) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk => (if S ⟨k, hk⟩ then 1 else 0) + cardAux S k (Nat.le_of_succ_le hk)

/-- Cardinality `|S|` of `S : Fin N → Bool`. -/
def card {N : Nat} (S : Fin N → Bool) : Nat :=
  cardAux S N (Nat.le_refl N)

theorem cardAux_add_compl {N : Nat} (S : Fin N → Bool) (k : Nat) (hk : k ≤ N) :
    cardAux S k hk + cardAux (compl S) k hk = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hrec := ih (Nat.le_of_succ_le hk)
    simp only [cardAux, compl]
    by_cases hsk : S ⟨k, hk⟩ = true <;> simp [hsk] <;> omega

theorem card_add_compl {N : Nat} (S : Fin N → Bool) :
    card S + card (compl S) = N :=
  cardAux_add_compl S N (Nat.le_refl N)

theorem card_le {N : Nat} (S : Fin N → Bool) : card S ≤ N := by
  have := card_add_compl S
  omega

/-- `S` is a vertex cover if every edge has at least one endpoint in `S`. -/
def IsVertexCover {N : Nat} (G : UGraph N) (S : Fin N → Bool) : Prop :=
  ∀ u v, G.adj u v → S u = true ∨ S v = true

/-- `I` is an independent set if no edge has both endpoints in `I`. -/
def IsIndependentSet {N : Nat} (G : UGraph N) (I : Fin N → Bool) : Prop :=
  ∀ u v, G.adj u v → ¬ (I u = true ∧ I v = true)

/-- Lemma 5.4(a): `S` is a vertex cover iff `V \ S` is an independent set. -/
theorem isVertexCover_iff_compl_isIndependentSet {N : Nat} (G : UGraph N)
    (S : Fin N → Bool) :
    IsVertexCover G S ↔ IsIndependentSet G (compl S) := by
  constructor
  · intro hvc u v hadj ⟨hu, hv⟩
    simp only [compl, Bool.not_eq_true'] at hu hv
    cases hvc u v hadj with
    | inl h => rw [h] at hu; cases hu
    | inr h => rw [h] at hv; cases hv
  · intro hind u v hadj
    cases hsu : S u with
    | true => exact Or.inl rfl
    | false =>
      cases hsv : S v with
      | true => exact Or.inr rfl
      | false =>
        exfalso
        exact hind u v hadj ⟨by simp [compl, hsu], by simp [compl, hsv]⟩

/-- Lemma 5.4(b): `G` has a vertex cover of size `≤ k` iff `G` has an independent set
    of size `≥ N - k`. -/
theorem vertexCover_le_iff_independentSet_ge {N : Nat} (G : UGraph N) (k : Nat) (hk : k ≤ N) :
    (∃ S : Fin N → Bool, IsVertexCover G S ∧ card S ≤ k) ↔
    (∃ I : Fin N → Bool, IsIndependentSet G I ∧ N - k ≤ card I) := by
  constructor
  · rintro ⟨S, hvc, hcard⟩
    refine ⟨compl S, (isVertexCover_iff_compl_isIndependentSet G S).mp hvc, ?_⟩
    have hsum := card_add_compl S
    omega
  · rintro ⟨I, hind, hcard⟩
    refine ⟨compl I, ?_, ?_⟩
    · rw [isVertexCover_iff_compl_isIndependentSet, compl_compl]
      exact hind
    · have hsum := card_add_compl I
      omega

/-! ### Part 2: Counting Helper for Partitioned Sets (Pigeonhole per Clause) -/

/-- Count elements of `S : Fin N → Bool` satisfying predicate `P : Fin N → Prop`
    within `{0, ..., k - 1}`. -/
noncomputable def countPredAux {N : Nat} (P : Fin N → Prop) : (k : Nat) → k ≤ N → Nat
  | 0, _ => 0
  | k + 1, hk =>
    open Classical in
    (if P ⟨k, hk⟩ then 1 else 0) + countPredAux P k (Nat.le_of_succ_le hk)

noncomputable def countPred {N : Nat} (P : Fin N → Prop) : Nat :=
  countPredAux P N (Nat.le_refl N)

theorem countPredAux_eq_cardAux {N : Nat} (S : Fin N → Bool) (k : Nat) (hk : k ≤ N) :
    countPredAux (fun v => S v = true) k hk = cardAux S k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [countPredAux, cardAux, ih (Nat.le_of_succ_le hk)]
    by_cases hsk : S ⟨k, hk⟩ = true <;> simp [hsk]

theorem countPred_eq_card {N : Nat} (S : Fin N → Bool) :
    countPred (fun v => S v = true) = card S :=
  countPredAux_eq_cardAux S N (Nat.le_refl N)

theorem countPredAux_le_one {N : Nat} (P : Fin N → Prop)
    (huniq : ∀ u v : Fin N, P u → P v → u = v) (k : Nat) (hk : k ≤ N) :
    countPredAux P k hk ≤ 1 ∧ (countPredAux P k hk = 1 ↔ ∃ u : Fin N, u.val < k ∧ P u) := by
  open Classical in
  induction k with
  | zero =>
    constructor
    · simp [countPredAux]
    · simp [countPredAux]
  | succ k ih =>
    have ⟨hle, hiff⟩ := ih (Nat.le_of_succ_le hk)
    simp only [countPredAux]
    by_cases hpk : P ⟨k, hk⟩
    · have hzero : countPredAux P k (Nat.le_of_succ_le hk) = 0 := by
        cases hval : countPredAux P k (Nat.le_of_succ_le hk) with
        | zero => rfl
        | succ c =>
          have h1 : countPredAux P k (Nat.le_of_succ_le hk) = 1 := by omega
          obtain ⟨u, hult, hpu⟩ := hiff.mp h1
          have heq := huniq u ⟨k, hk⟩ hpu hpk
          have : u.val = k := congrArg Fin.val heq
          omega
      simp only [hpk, ↓reduceIte, hzero, Nat.add_zero]
      exact ⟨Nat.le_refl 1, ⟨fun _ => ⟨⟨k, hk⟩, Nat.lt_succ_self k, hpk⟩, fun _ => trivial⟩⟩
    · simp only [hpk, ↓reduceIte, Nat.zero_add]
      refine ⟨hle, ?_⟩
      rw [hiff]
      constructor
      · rintro ⟨u, hult, hpu⟩
        exact ⟨u, Nat.lt_succ_of_lt hult, hpu⟩
      · rintro ⟨u, hult, hpu⟩
        have hne : u.val ≠ k := by
          intro heq
          have : u = ⟨k, hk⟩ := Fin.ext heq
          rw [this] at hpu
          exact hpk hpu
        exact ⟨u, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hult) hne, hpu⟩

/-- Sum of `f : Fin m → Nat` over `{0, ..., r - 1}`. -/
def sumFinAux {m : Nat} (f : Fin m → Nat) : (r : Nat) → r ≤ m → Nat
  | 0, _ => 0
  | r + 1, hr => f ⟨r, hr⟩ + sumFinAux f r (Nat.le_of_succ_le hr)

def sumFin {m : Nat} (f : Fin m → Nat) : Nat :=
  sumFinAux f m (Nat.le_refl m)

theorem sumFinAux_add {m : Nat} (f g : Fin m → Nat) (r : Nat) (hr : r ≤ m) :
    sumFinAux (fun j => f j + g j) r hr = sumFinAux f r hr + sumFinAux g r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [sumFinAux, ih (Nat.le_of_succ_le hr)]
    omega

theorem sumFinAux_indicator {m : Nat} (c : Fin m) (r : Nat) (hr : r ≤ m) :
    sumFinAux (fun j => if c = j then 1 else 0) r hr = if c.val < r then 1 else 0 := by
  induction r with
  | zero => simp [sumFinAux]
  | succ r ih =>
    simp only [sumFinAux, ih (Nat.le_of_succ_le hr)]
    by_cases heq : c.val = r
    · have hcf : c = ⟨r, hr⟩ := Fin.ext heq
      simp [hcf]
    · have hne : c ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h)
      by_cases hlt : c.val < r
      · have hlt' : c.val < r + 1 := Nat.lt_succ_of_lt hlt
        simp [hne, hlt, hlt']
      · have hnlt' : ¬ c.val < r + 1 := by omega
        simp [hne, hlt, hnlt']

/-- Double-counting: `|S|` equals the sum over clauses `j` of `|{v ∈ S : cls v = j}|`. -/
theorem card_eq_sum_fibers {N m : Nat} (S : Fin N → Bool) (cls : Fin N → Fin m) :
    card S = sumFin (fun j => countPred (fun v => S v = true ∧ cls v = j)) := by
  open Classical in
  suffices h : ∀ (k : Nat) (hk : k ≤ N),
      cardAux S k hk = sumFinAux (fun j => countPredAux (fun v => S v = true ∧ cls v = j) k hk) m (Nat.le_refl m) by
    exact h N (Nat.le_refl N)
  intro k hk
  induction k with
  | zero =>
    simp only [cardAux, countPredAux]
    have hzero : ∀ (r : Nat) (hr : r ≤ m), sumFinAux (fun (_ : Fin m) => 0) r hr = 0 := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr => simp [sumFinAux, ihr (Nat.le_of_succ_le hr)]
    exact (hzero m (Nat.le_refl m)).symm
  | succ k ih =>
    have hrec := ih (Nat.le_of_succ_le hk)
    simp only [cardAux, countPredAux]
    rw [sumFinAux_add]
    rw [← hrec]
    have hzero : ∀ (r : Nat) (hr : r ≤ m), sumFinAux (fun (_ : Fin m) => 0) r hr = 0 := by
      intro r hr
      induction r with
      | zero => rfl
      | succ r ihr => simp [sumFinAux, ihr (Nat.le_of_succ_le hr)]
    by_cases hsk : S ⟨k, hk⟩ = true
    · simp only [hsk, true_and, ↓reduceIte]
      have hcl : (fun j => if cls ⟨k, hk⟩ = j then 1 else 0) = (fun j => if cls ⟨k, hk⟩ = j then 1 else 0) := rfl
      rw [sumFinAux_indicator]
      simp [(cls ⟨k, hk⟩).isLt]
    · simp [hsk, hzero m (Nat.le_refl m)]

/-- If `f j ≤ 1` for all `j : Fin m` and `m ≤ sumFin f`, then `f j = 1` for every `j`. -/
theorem all_eq_one_of_le_one_and_sum_ge {m : Nat} (f : Fin m → Nat)
    (hle : ∀ j, f j ≤ 1) (hsum : m ≤ sumFin f) : ∀ j, f j = 1 := by
  have haux : ∀ (r : Nat) (hr : r ≤ m),
      sumFinAux f r hr ≤ r ∧ (r ≤ sumFinAux f r hr → ∀ j : Fin m, j.val < r → f j = 1) := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨Nat.le_refl 0, fun _ j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | succ r ih =>
      have ⟨hrec_le, hrec_all⟩ := ih (Nat.le_of_succ_le hr)
      have hfr : f ⟨r, hr⟩ ≤ 1 := hle ⟨r, hr⟩
      simp only [sumFinAux]
      constructor
      · omega
      · intro hge j hj
        have hfr_eq : f ⟨r, hr⟩ = 1 := by omega
        have hrec_ge : r ≤ sumFinAux f r (Nat.le_of_succ_le hr) := by omega
        by_cases heq : j.val = r
        · have : j = ⟨r, hr⟩ := Fin.ext heq
          rw [this]
          exact hfr_eq
        · exact hrec_all hrec_ge j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) heq)
  intro j
  exact (haux m (Nat.le_refl m)).2 hsum j j.isLt

/-- If `f j = 1` for all `j : Fin m`, then `sumFin f = m`. -/
theorem sumFin_eq_of_all_one {m : Nat} (f : Fin m → Nat) (hall : ∀ j, f j = 1) :
    sumFin f = m := by
  have haux : ∀ (r : Nat) (hr : r ≤ m), sumFinAux f r hr = r := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      simp only [sumFinAux, hall ⟨r, hr⟩, ih (Nat.le_of_succ_le hr)]
      omega
  exact haux m (Nat.le_refl m)

/-! ### Part 3: CNF Formulas and Conflict Graph `G_φ` -/

/-- A propositional literal over natural-number variables. -/
structure Lit where
  var : Nat
  pol : Bool
deriving DecidableEq, Repr

def Lit.neg (l : Lit) : Lit := ⟨l.var, !l.pol⟩

@[simp] theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.pol then α l.var else !(α l.var)

@[simp] theorem Lit.eval_neg (α : Nat → Bool) (l : Lit) :
    l.neg.eval α = !(l.eval α) := by
  cases l with
  | mk v p => cases p <;> cases hv : α v <;> simp [Lit.neg, Lit.eval, hv]

/-- A CNF formula represented directly by its `m` clauses and `N` literal occurrences:
    each occurrence `u : Fin N` belongs to clause `clauseOf u : Fin m` and carries
    literal `litOf u : Lit`. -/
structure CNFFormula where
  numClauses : Nat
  numOccs : Nat
  clauseOf : Fin numOccs → Fin numClauses
  litOf : Fin numOccs → Lit

/-- Assignment `α` satisfies CNF formula `φ` iff every clause `j` contains at least
    one literal occurrence evaluating to `true`. -/
def Satisfies (α : Nat → Bool) (φ : CNFFormula) : Prop :=
  ∀ j : Fin φ.numClauses, ∃ u : Fin φ.numOccs, φ.clauseOf u = j ∧ (φ.litOf u).eval α = true

def Satisfiable (φ : CNFFormula) : Prop :=
  ∃ α : Nat → Bool, Satisfies α φ

/-- The conflict graph `G_φ` of Theorem 8.1:
    - one vertex per literal occurrence (`Fin φ.numOccs`),
    - an edge between distinct occurrences in the same clause (clause cliques),
    - an edge between distinct occurrences of complementary literals. -/
def conflictGraph (φ : CNFFormula) : UGraph φ.numOccs where
  adj u v := u ≠ v ∧ (φ.clauseOf u = φ.clauseOf v ∨ φ.litOf u = (φ.litOf v).neg)
  symm := by
    rintro u v ⟨hne, hor⟩
    refine ⟨hne.symm, ?_⟩
    cases hor with
    | inl hcl => exact Or.inl hcl.symm
    | inr hneg =>
      right
      have := congrArg Lit.neg hneg
      simpa using this.symm
  loopless := by
    intro u ⟨hne, _⟩
    exact hne rfl

/-- Theorem 8.1 (`SAT ≤_p INDSET`): `φ` is satisfiable iff `G_φ` has an independent
    set of size at least `m = φ.numClauses`. -/
theorem sat_iff_indset (φ : CNFFormula) :
    Satisfiable φ ↔
      ∃ I : Fin φ.numOccs → Bool, IsIndependentSet (conflictGraph φ) I ∧ φ.numClauses ≤ card I := by
  open Classical in
  constructor
  · rintro ⟨α, hsat⟩
    -- Pick one true literal occurrence per clause via Choice.
    let pick : Fin φ.numClauses → Fin φ.numOccs := fun j => Classical.choose (hsat j)
    have hpick_cl : ∀ j, φ.clauseOf (pick j) = j := fun j => (Classical.choose_spec (hsat j)).1
    have hpick_val : ∀ j, (φ.litOf (pick j)).eval α = true := fun j => (Classical.choose_spec (hsat j)).2
    let I : Fin φ.numOccs → Bool := fun u => decide (∃ j : Fin φ.numClauses, pick j = u)
    refine ⟨I, ?_, ?_⟩
    · -- I is an independent set in conflictGraph φ
      rintro u v ⟨hne, hor⟩ ⟨hu, hv⟩
      have hu' : ∃ j, pick j = u := of_decide_eq_true hu
      have hv' : ∃ j', pick j' = v := of_decide_eq_true hv
      obtain ⟨j, rfl⟩ := hu'
      obtain ⟨j', rfl⟩ := hv'
      cases hor with
      | inl hcl =>
        rw [hpick_cl j, hpick_cl j'] at hcl
        subst hcl
        exact hne rfl
      | inr hcomp =>
        have h1 := hpick_val j
        have h2 := hpick_val j'
        rw [hcomp, Lit.eval_neg, h2] at h1
        cases h1
    · -- card I = φ.numClauses
      rw [card_eq_sum_fibers I φ.clauseOf]
      have hall : ∀ j : Fin φ.numClauses,
          countPred (fun v => I v = true ∧ φ.clauseOf v = j) = 1 := by
        intro j
        have huniq : ∀ u v : Fin φ.numOccs,
            (I u = true ∧ φ.clauseOf u = j) → (I v = true ∧ φ.clauseOf v = j) → u = v := by
          rintro u v ⟨hu, hcu⟩ ⟨hv, hcv⟩
          obtain ⟨j₁, rfl⟩ := of_decide_eq_true hu
          obtain ⟨j₂, rfl⟩ := of_decide_eq_true hv
          rw [hpick_cl j₁] at hcu
          rw [hpick_cl j₂] at hcv
          subst hcu; subst hcv; rfl
        have hspec := countPredAux_le_one (fun v => I v = true ∧ φ.clauseOf v = j) huniq
          φ.numOccs (Nat.le_refl φ.numOccs)
        exact hspec.2.mpr ⟨pick j, (pick j).isLt, decide_eq_true ⟨j, rfl⟩, hpick_cl j⟩
      rw [sumFin_eq_of_all_one _ hall]
      exact Nat.le_refl φ.numClauses
  · rintro ⟨I, hind, hcard⟩
    -- Each clause has at most 1 vertex in I (because vertices in the same clause form a clique).
    have huniq_cl : ∀ j : Fin φ.numClauses, ∀ u v : Fin φ.numOccs,
        (I u = true ∧ φ.clauseOf u = j) → (I v = true ∧ φ.clauseOf v = j) → u = v := by
      rintro j u v ⟨hu, hcu⟩ ⟨hv, hcv⟩
      apply Classical.byContradiction
      intro hne
      have hadj : (conflictGraph φ).adj u v := ⟨hne, Or.inl (hcu.trans hcv.symm)⟩
      exact hind u v hadj ⟨hu, hv⟩
    have hle1 : ∀ j : Fin φ.numClauses,
        countPred (fun v => I v = true ∧ φ.clauseOf v = j) ≤ 1 := fun j =>
      (countPredAux_le_one (fun v => I v = true ∧ φ.clauseOf v = j) (huniq_cl j)
        φ.numOccs (Nat.le_refl φ.numOccs)).1
    rw [card_eq_sum_fibers I φ.clauseOf] at hcard
    have heq1 := all_eq_one_of_le_one_and_sum_ge _ hle1 hcard
    -- Define truth assignment α from the selected literals in I.
    let α : Nat → Bool := fun x =>
      decide (∃ u : Fin φ.numOccs, I u = true ∧ φ.litOf u = ⟨x, true⟩)
    refine ⟨α, fun j => ?_⟩
    have hj1 := heq1 j
    have hex := (countPredAux_le_one (fun v => I v = true ∧ φ.clauseOf v = j) (huniq_cl j)
      φ.numOccs (Nat.le_refl φ.numOccs)).2.mp hj1
    obtain ⟨u, _, huI, hucl⟩ := hex
    refine ⟨u, hucl, ?_⟩
    cases hl : φ.litOf u with
    | mk x p =>
      cases p with
      | true =>
        simp only [Lit.eval, ↓reduceIte, α]
        exact decide_eq_true ⟨u, huI, hl⟩
      | false =>
        simp only [Lit.eval, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', α]
        apply decide_eq_false
        rintro ⟨v, hvI, hlv⟩
        have hne : u ≠ v := by
          intro heq
          subst heq
          rw [hl] at hlv
          cases hlv
        have hcomp : φ.litOf u = (φ.litOf v).neg := by
          rw [hl, hlv]
          rfl
        exact hind u v ⟨hne, Or.inr hcomp⟩ ⟨huI, hvI⟩

/-- Theorem 8.2 (`SAT ≤_p VERTEXCOVER`): if `m ≤ N` (e.g., every clause is nonempty),
    then `φ` is satisfiable iff `G_φ` has a vertex cover of size at most `N - m`. -/
theorem sat_iff_vertexCover (φ : CNFFormula) (hm : φ.numClauses ≤ φ.numOccs) :
    Satisfiable φ ↔
      ∃ S : Fin φ.numOccs → Bool,
        IsVertexCover (conflictGraph φ) S ∧ card S ≤ φ.numOccs - φ.numClauses := by
  rw [sat_iff_indset]
  have hsub : φ.numOccs - (φ.numOccs - φ.numClauses) = φ.numClauses := by omega
  have hvc := vertexCover_le_iff_independentSet_ge (conflictGraph φ)
    (φ.numOccs - φ.numClauses) (Nat.sub_le _ _)
  rw [hsub] at hvc
  exact hvc.symm

#print axioms isVertexCover_iff_compl_isIndependentSet
#print axioms vertexCover_le_iff_independentSet_ge
#print axioms sat_iff_indset
#print axioms sat_iff_vertexCover

end ComplexityTheory.KarpReductions
