/-!
# Theorem 195: Büchi–Elgot–Trakhtenbrot Core (DFA Acceptance in Existential MSO Logic)

## Formalized Results
1. `dfaToEMSO`: Explicit translation of any Deterministic Finite Automaton `M` with `q` states
   over alphabet `Fin α` into an Existential Monadic Second-Order (EMSO) sentence
   `∃ X_0 ... ∃ X_{q-1}, φ_FO` over word positions `{0, ..., |w|}`.
2. `dfaToEMSO_is_emso`: `dfaToEMSO M` is syntactically an existential MSO formula (a prefix of
   `q` second-order existential quantifiers over a purely first-order body).
3. `buchi_elgot_trakhtenbrot_dfa_to_emso`: For every DFA `M` and every word `w : List (Fin α)`,
   `M.accepts w = true ↔ evalMSO w emptyFO emptySO (dfaToEMSO M)`.
-/

namespace ComplexityTheory.BuchiElgotTrakhtenbrot

/-! ### Part 1: Deterministic Finite Automata (DFAs) -/

/-- A Deterministic Finite Automaton with alphabet `Fin α` and state space `Fin q`. -/
structure DFA (α q : Nat) where
  start : Fin q
  delta : Fin q → Fin α → Fin q
  accept : Fin q → Bool

/-- Run a DFA `M` from state `s` on word `w`. -/
def DFA.runFrom {α q : Nat} (M : DFA α q) : Fin q → List (Fin α) → Fin q
  | s, [] => s
  | s, a :: rest => M.runFrom (M.delta s a) rest

/-- State of `M` after reading the first `i` symbols of `w` (`0 ≤ i ≤ w.length`). -/
def DFA.stateAt {α q : Nat} (M : DFA α q) (w : List (Fin α)) : Nat → Fin q
  | 0 => M.start
  | i + 1 =>
    if h : i < w.length then
      M.delta (M.stateAt w i) (w[i]'h)
    else M.stateAt w i

/-- Acceptance predicate of `M` on word `w`. -/
def DFA.accepts {α q : Nat} (M : DFA α q) (w : List (Fin α)) : Bool :=
  M.accept (M.runFrom M.start w)

private theorem runFrom_eq_stateAt_gen {α q : Nat} (M : DFA α q) (w : List (Fin α)) :
    ∀ (k : Nat) (_hk : k ≤ w.length),
      M.runFrom (M.stateAt w k) (w.drop k) = M.runFrom M.start w := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hklt : k < w.length := by omega
    have hdrop : w.drop k = (w[k]'hklt) :: w.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have hstep := ih (by omega)
    rw [hdrop] at hstep
    simp only [DFA.runFrom] at hstep
    have hst : M.stateAt w (k + 1) = M.delta (M.stateAt w k) (w[k]'hklt) := by
      simp [DFA.stateAt, hklt]
    rw [hst]
    exact hstep

private theorem runFrom_eq_stateAt {α q : Nat} (M : DFA α q) (w : List (Fin α)) :
    M.runFrom M.start w = M.stateAt w w.length := by
  have h := runFrom_eq_stateAt_gen M w w.length (Nat.le_refl _)
  rw [List.drop_length] at h
  exact h.symm

/-! ### Part 2: Monadic Second-Order Logic (MSO) on Finite Words -/

/-- Monadic Second-Order (MSO) formulas over alphabet `Fin α` with position domain `Fin (w.length + 1)`
    (representing the `|w| + 1` run positions `0, ..., |w|`, where letter `w[i]` labels edge `i → i + 1`). -/
inductive MSOFormula (α : Nat) where
  | top : MSOFormula α
  | bot : MSOFormula α
  | letter : Nat → Fin α → MSOFormula α      -- `w[x] = a` (with `x < |w|`)
  | mem : Nat → Nat → MSOFormula α           -- `x ∈ X`
  | succ : Nat → Nat → MSOFormula α          -- `y = x + 1`
  | isFirst : Nat → MSOFormula α             -- `x = 0`
  | isLast : Nat → MSOFormula α              -- `x = |w|`
  | neg : MSOFormula α → MSOFormula α
  | and : MSOFormula α → MSOFormula α → MSOFormula α
  | or : MSOFormula α → MSOFormula α → MSOFormula α
  | imp : MSOFormula α → MSOFormula α → MSOFormula α
  | foForall : Nat → MSOFormula α → MSOFormula α
  | foExists : Nat → MSOFormula α → MSOFormula α
  | soExists : Nat → MSOFormula α → MSOFormula α

/-- Purely first-order MSO formula (no second-order quantifiers). -/
def isFirstOrder {α : Nat} : MSOFormula α → Prop
  | MSOFormula.top => True
  | MSOFormula.bot => True
  | MSOFormula.letter _ _ => True
  | MSOFormula.mem _ _ => True
  | MSOFormula.succ _ _ => True
  | MSOFormula.isFirst _ => True
  | MSOFormula.isLast _ => True
  | MSOFormula.neg φ => isFirstOrder φ
  | MSOFormula.and φ ψ => isFirstOrder φ ∧ isFirstOrder ψ
  | MSOFormula.or φ ψ => isFirstOrder φ ∧ isFirstOrder ψ
  | MSOFormula.imp φ ψ => isFirstOrder φ ∧ isFirstOrder ψ
  | MSOFormula.foForall _ φ => isFirstOrder φ
  | MSOFormula.foExists _ φ => isFirstOrder φ
  | MSOFormula.soExists _ _ => False

/-- Existential MSO (EMSO) formula: a prefix of `soExists` quantifiers over a first-order body. -/
def isEMSO {α : Nat} : MSOFormula α → Prop
  | MSOFormula.soExists _ φ => isEMSO φ
  | φ => isFirstOrder φ

/-- Update a variable environment at index `v`. -/
def envUpdate {β : Type} (env : Nat → β) (v : Nat) (val : β) : Nat → β :=
  fun k => if k = v then val else env k

/-- Semantics of MSO formulas on word `w : List (Fin α)` over run positions `Fin (w.length + 1)`. -/
def evalMSO {α : Nat} (w : List (Fin α)) :
    (Nat → Fin (w.length + 1)) → (Nat → Fin (w.length + 1) → Bool) → MSOFormula α → Prop
  | _, _, MSOFormula.top => True
  | _, _, MSOFormula.bot => False
  | fo, _, MSOFormula.letter v a =>
      ∃ h : (fo v).val < w.length, w[(fo v).val]'h = a
  | fo, so, MSOFormula.mem X v => so X (fo v) = true
  | fo, _, MSOFormula.succ v₁ v₂ => (fo v₂).val = (fo v₁).val + 1
  | fo, _, MSOFormula.isFirst v => (fo v).val = 0
  | fo, _, MSOFormula.isLast v => (fo v).val = w.length
  | fo, so, MSOFormula.neg φ => ¬ evalMSO w fo so φ
  | fo, so, MSOFormula.and φ ψ => evalMSO w fo so φ ∧ evalMSO w fo so ψ
  | fo, so, MSOFormula.or φ ψ => evalMSO w fo so φ ∨ evalMSO w fo so ψ
  | fo, so, MSOFormula.imp φ ψ => evalMSO w fo so φ → evalMSO w fo so ψ
  | fo, so, MSOFormula.foForall v φ => ∀ p : Fin (w.length + 1), evalMSO w (envUpdate fo v p) so φ
  | fo, so, MSOFormula.foExists v φ => ∃ p : Fin (w.length + 1), evalMSO w (envUpdate fo v p) so φ
  | fo, so, MSOFormula.soExists X φ =>
      ∃ S : Fin (w.length + 1) → Bool, evalMSO w fo (envUpdate so X S) φ

/-! ### Part 3: Big Conjunction & Disjunction Helpers -/

def bigAnd {α : Nat} : List (MSOFormula α) → MSOFormula α
  | [] => MSOFormula.top
  | φ :: rest => MSOFormula.and φ (bigAnd rest)

def bigOr {α : Nat} : List (MSOFormula α) → MSOFormula α
  | [] => MSOFormula.bot
  | φ :: rest => MSOFormula.or φ (bigOr rest)

private theorem isFirstOrder_bigAnd {α : Nat} (L : List (MSOFormula α))
    (h : ∀ φ ∈ L, isFirstOrder φ) : isFirstOrder (bigAnd L) := by
  induction L with
  | nil => trivial
  | cons φ rest ih =>
    exact ⟨h φ (List.mem_cons_self ..), ih (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))⟩

private theorem isFirstOrder_bigOr {α : Nat} (L : List (MSOFormula α))
    (h : ∀ φ ∈ L, isFirstOrder φ) : isFirstOrder (bigOr L) := by
  induction L with
  | nil => trivial
  | cons φ rest ih =>
    exact ⟨h φ (List.mem_cons_self ..), ih (fun ψ hψ => h ψ (List.mem_cons_of_mem φ hψ))⟩

private theorem evalMSO_bigAnd {α : Nat} (w : List (Fin α))
    (fo : Nat → Fin (w.length + 1)) (so : Nat → Fin (w.length + 1) → Bool)
    (L : List (MSOFormula α)) :
    evalMSO w fo so (bigAnd L) ↔ ∀ φ ∈ L, evalMSO w fo so φ := by
  induction L with
  | nil => simp [bigAnd, evalMSO]
  | cons φ rest ih =>
    simp only [bigAnd, evalMSO, ih, List.mem_cons]
    constructor
    · intro ⟨h1, h2⟩ ψ hψ
      rcases hψ with rfl | hrest
      · exact h1
      · exact h2 ψ hrest
    · intro hall
      exact ⟨hall φ (Or.inl rfl), fun ψ hψ => hall ψ (Or.inr hψ)⟩

private theorem evalMSO_bigOr {α : Nat} (w : List (Fin α))
    (fo : Nat → Fin (w.length + 1)) (so : Nat → Fin (w.length + 1) → Bool)
    (L : List (MSOFormula α)) :
    evalMSO w fo so (bigOr L) ↔ ∃ φ ∈ L, evalMSO w fo so φ := by
  induction L with
  | nil => simp [bigOr, evalMSO]
  | cons φ rest ih =>
    simp only [bigOr, evalMSO, ih, List.mem_cons]
    constructor
    · intro h
      rcases h with h1 | ⟨ψ, hψ, hev⟩
      · exact ⟨φ, Or.inl rfl, h1⟩
      · exact ⟨ψ, Or.inr hψ, hev⟩
    · intro ⟨ψ, hψ, hev⟩
      rcases hψ with rfl | hrest
      · exact Or.inl hev
      · exact Or.inr ⟨ψ, hrest, hev⟩

/-! ### Part 4: Explicit DFA-to-EMSO Translation -/

/-- Wrap `φ` in `k` existential second-order quantifiers `∃ X_0 ... ∃ X_{k-1}, φ`. -/
def wrapSOExists {α : Nat} : Nat → MSOFormula α → MSOFormula α
  | 0, φ => φ
  | k + 1, φ => MSOFormula.soExists k (wrapSOExists k φ)

private theorem isEMSO_wrapSOExists {α : Nat} (k : Nat) (φ : MSOFormula α) (h : isFirstOrder φ) :
    isEMSO (wrapSOExists k φ) := by
  induction k with
  | zero => cases φ <;> first | exact h | exact False.elim h
  | succ k ih => exact ih

/-- First-order body encoding a valid accepting run of `M` in set variables `0, ..., q - 1`:
    - `fo 0` is position `x`, `fo 1` is position `y`.
    1. Partition: every position `x` belongs to at least one `X_s` and no two distinct `X_s, X_t`.
    2. Start: position `0` belongs to `X_{M.start}`.
    3. Transitions: for all `x, y` with `y = x + 1`, all `s : Fin q`, all `a : Fin α`,
       if `x ∈ X_s` and `w[x] = a`, then `y ∈ X_{M.delta s a}`.
    4. Acceptance: position `|w|` belongs to some `X_s` with `M.accept s = true`. -/
def dfaRunBody {α q : Nat} (M : DFA α q) : MSOFormula α :=
  let cover : MSOFormula α :=
    MSOFormula.foForall 0 (bigOr ((List.finRange q).map (fun s => MSOFormula.mem s.val 0)))
  let disjoint : MSOFormula α :=
    MSOFormula.foForall 0 (bigAnd ((List.finRange q).flatMap (fun s =>
      (List.finRange q).map (fun t =>
        if s = t then MSOFormula.top
        else MSOFormula.imp (MSOFormula.mem s.val 0) (MSOFormula.neg (MSOFormula.mem t.val 0))))))
  let startCond : MSOFormula α :=
    MSOFormula.foForall 0 (MSOFormula.imp (MSOFormula.isFirst 0) (MSOFormula.mem M.start.val 0))
  let transCond : MSOFormula α :=
    MSOFormula.foForall 0 (MSOFormula.foForall 1 (MSOFormula.imp (MSOFormula.succ 0 1)
      (bigAnd ((List.finRange q).flatMap (fun s =>
        (List.finRange α).map (fun a =>
          MSOFormula.imp (MSOFormula.and (MSOFormula.mem s.val 0) (MSOFormula.letter 0 a))
            (MSOFormula.mem (M.delta s a).val 1)))))))
  let acceptCond : MSOFormula α :=
    MSOFormula.foForall 0 (MSOFormula.imp (MSOFormula.isLast 0)
      (bigOr ((List.finRange q).map (fun s =>
        if M.accept s then MSOFormula.mem s.val 0 else MSOFormula.bot))))
  MSOFormula.and cover (MSOFormula.and disjoint (MSOFormula.and startCond (MSOFormula.and transCond acceptCond)))

/-- Full EMSO sentence `∃ X_{q-1} ... ∃ X_0, dfaRunBody M`. -/
def dfaToEMSO {α q : Nat} (M : DFA α q) : MSOFormula α :=
  wrapSOExists q (dfaRunBody M)

private theorem isFirstOrder_dfaRunBody {α q : Nat} (M : DFA α q) :
    isFirstOrder (dfaRunBody M) := by
  unfold dfaRunBody
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply isFirstOrder_bigOr
    intro φ hφ; simp only [List.mem_map] at hφ; obtain ⟨_, _, rfl⟩ := hφ; trivial
  · apply isFirstOrder_bigAnd
    intro φ hφ; simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨s, _, t, _, rfl⟩ := hφ
    by_cases h : s = t <;> simp [h, isFirstOrder]
  · exact ⟨trivial, trivial⟩
  · refine ⟨trivial, ?_⟩
    apply isFirstOrder_bigAnd
    intro φ hφ; simp only [List.mem_flatMap, List.mem_map] at hφ
    obtain ⟨_, _, _, _, rfl⟩ := hφ
    exact ⟨⟨trivial, trivial⟩, trivial⟩
  · refine ⟨trivial, ?_⟩
    apply isFirstOrder_bigOr
    intro φ hφ; simp only [List.mem_map] at hφ
    obtain ⟨s, _, rfl⟩ := hφ
    cases M.accept s <;> trivial

/-- **Theorem 195a (Syntactic EMSO Membership)**:
    For every DFA `M`, `dfaToEMSO M` is an existential MSO formula. -/
theorem dfaToEMSO_is_emso {α q : Nat} (M : DFA α q) : isEMSO (dfaToEMSO M) :=
  isEMSO_wrapSOExists q (dfaRunBody M) (isFirstOrder_dfaRunBody M)

/-! ### Part 5: Semantic Equivalence `M.accepts w = true ↔ evalMSO w (dfaToEMSO M)` -/

private theorem evalMSO_wrapSOExists_iff {α : Nat} (w : List (Fin α))
    (fo : Nat → Fin (w.length + 1)) (so : Nat → Fin (w.length + 1) → Bool)
    (k : Nat) (φ : MSOFormula α) :
    evalMSO w fo so (wrapSOExists k φ) ↔
      ∃ assign : Fin k → Fin (w.length + 1) → Bool,
        evalMSO w fo (fun v => if h : v < k then assign ⟨v, h⟩ else so v) φ := by
  induction k generalizing so with
  | zero =>
    simp only [wrapSOExists]
    constructor
    · intro h
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      have heq : (fun v => if h : v < 0 then Fin.elim0 ⟨v, h⟩ else so v) = so := by
        funext v; simp
      rwa [heq]
    · intro ⟨assign, h⟩
      have heq : (fun v => if h : v < 0 then assign ⟨v, h⟩ else so v) = so := by
        funext v; simp
      rwa [heq] at h
  | succ k ih =>
    simp only [wrapSOExists, evalMSO, ih]
    constructor
    · intro ⟨Sk, assign, h⟩
      refine ⟨fun i => if hi : i.val < k then assign ⟨i.val, hi⟩ else Sk, ?_⟩
      have heq : (fun v => if hv : v < k + 1 then (if hi : v < k then assign ⟨v, hi⟩ else Sk) else so v) =
          (fun v => if hv : v < k then assign ⟨v, hv⟩ else envUpdate so k Sk v) := by
        funext v
        by_cases hlt : v < k
        · have hlt' : v < k + 1 := by omega
          simp [hlt, hlt']
        · by_cases heqk : v = k
          · subst heqk; simp [envUpdate]
          · have hlt' : ¬(v < k + 1) := by omega
            simp [hlt, hlt', envUpdate, heqk]
      rwa [heq]
    · intro ⟨assign, h⟩
      refine ⟨assign ⟨k, Nat.lt_succ_self k⟩, fun i => assign ⟨i.val, by omega⟩, ?_⟩
      have heq : (fun v => if hv : v < k then assign ⟨v, by omega⟩ else envUpdate so k (assign ⟨k, Nat.lt_succ_self k⟩) v) =
          (fun v => if hv : v < k + 1 then assign ⟨v, hv⟩ else so v) := by
        funext v
        by_cases hlt : v < k
        · have hlt' : v < k + 1 := by omega
          simp [hlt, hlt']
        · by_cases heqk : v = k
          · subst heqk; simp [envUpdate]
          · have hlt' : ¬(v < k + 1) := by omega
            simp [hlt, hlt', envUpdate, heqk]
      rwa [heq]

/-- **Theorem 195b (Büchi–Elgot–Trakhtenbrot Core: DFA → EMSO Equivalence)**:
    For every DFA `M : DFA α q` and every word `w : List (Fin α)`,
    `M.accepts w = true` if and only if `w` satisfies the existential MSO sentence `dfaToEMSO M`. -/
theorem buchi_elgot_trakhtenbrot_dfa_to_emso {α q : Nat} (M : DFA α q) (w : List (Fin α))
    (fo : Nat → Fin (w.length + 1)) (so : Nat → Fin (w.length + 1) → Bool) :
    M.accepts w = true ↔ evalMSO w fo so (dfaToEMSO M) := by
  unfold dfaToEMSO
  rw [evalMSO_wrapSOExists_iff]
  constructor
  · intro hacc
    -- Witness: `assign s p = decide (M.stateAt w p.val = s)`.
    refine ⟨fun s p => decide (M.stateAt w p.val = s), ?_⟩
    let so' : Nat → Fin (w.length + 1) → Bool :=
      fun v => if h : v < q then (fun p => decide (M.stateAt w p.val = ⟨v, h⟩)) else so v
    change evalMSO w fo so' (dfaRunBody M)
    unfold dfaRunBody
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Cover: every position `p` belongs to `X_{M.stateAt w p.val}`.
      intro p
      rw [evalMSO_bigOr]
      refine ⟨MSOFormula.mem (M.stateAt w p.val).val 0, ?_, ?_⟩
      · simp only [List.mem_map]; exact ⟨M.stateAt w p.val, List.mem_finRange _, rfl⟩
      · simp [evalMSO, envUpdate, so', (M.stateAt w p.val).isLt]
    · -- 2. Disjoint: no position belongs to two distinct `X_s, X_t`.
      intro p
      rw [evalMSO_bigAnd]
      intro φ hφ
      simp only [List.mem_flatMap, List.mem_map] at hφ
      obtain ⟨s, _, t, _, rfl⟩ := hφ
      by_cases hst : s = t
      · simp [hst, evalMSO]
      · simp only [hst, ite_false, evalMSO, envUpdate, so', s.isLt, t.isLt, dite_true,
          decide_eq_true_eq]
        intro hs ht
        exact hst (hs.symm.trans ht)
    · -- 3. Start: position `0` belongs to `X_{M.start}`.
      intro p hp0
      simp only [evalMSO, envUpdate, so', M.start.isLt, dite_true, decide_eq_true_eq] at hp0 ⊢
      rw [hp0]; rfl
    · -- 4. Transitions: if `p₂ = p₁ + 1`, `p₁ ∈ X_s`, `w[p₁] = a`, then `p₂ ∈ X_{M.delta s a}`.
      intro p₁ p₂ hsucc
      rw [evalMSO_bigAnd]
      intro φ hφ
      simp only [List.mem_flatMap, List.mem_map] at hφ
      obtain ⟨s, _, a, _, rfl⟩ := hφ
      simp only [evalMSO, envUpdate, so', s.isLt, (M.delta s a).isLt, dite_true,
        decide_eq_true_eq] at hsucc ⊢
      intro ⟨hs, hlt, hwa⟩
      rw [hsucc]
      simp only [DFA.stateAt, hlt, dite_true]
      rw [hs, hwa]
    · -- 5. Accept: position `|w|` belongs to some accepting `X_s`.
      intro p hplast
      rw [evalMSO_bigOr]
      simp only [evalMSO, envUpdate, ite_true] at hplast
      let sLast := M.stateAt w w.length
      have hsLast_acc : M.accept sLast = true := by
        unfold DFA.accepts at hacc
        rwa [runFrom_eq_stateAt] at hacc
      refine ⟨if M.accept sLast then MSOFormula.mem sLast.val 0 else MSOFormula.bot, ?_, ?_⟩
      · simp only [List.mem_map]; exact ⟨sLast, List.mem_finRange _, rfl⟩
      · simp only [hsLast_acc, ite_true, evalMSO, envUpdate, so', sLast.isLt, dite_true,
          decide_eq_true_eq]
        rw [hplast]
  · intro ⟨assign, hbody⟩
    let so' : Nat → Fin (w.length + 1) → Bool :=
      fun v => if h : v < q then assign ⟨v, h⟩ else so v
    change evalMSO w fo so' (dfaRunBody M) at hbody
    unfold dfaRunBody at hbody
    obtain ⟨hcover, hdisj, hstart, htrans, haccept⟩ := hbody
    -- Prove by induction on `i ≤ w.length` that `assign (M.stateAt w i) ⟨i, _⟩ = true`.
    have hrun : ∀ (i : Nat) (hi : i < w.length + 1), assign (M.stateAt w i) ⟨i, hi⟩ = true := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 := hstart ⟨0, hi⟩ rfl
        simpa [evalMSO, envUpdate, so', M.start.isLt, DFA.stateAt] using h0
      | succ i ih =>
        intro hi
        have hilt : i < w.length := by omega
        have hprev := ih (by omega)
        have htr := htrans ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [evalMSO, envUpdate])
        rw [evalMSO_bigAnd] at htr
        let s := M.stateAt w i
        let a := w[i]'hilt
        have hmem_tr : MSOFormula.imp (MSOFormula.and (MSOFormula.mem s.val 0) (MSOFormula.letter 0 a))
            (MSOFormula.mem (M.delta s a).val 1) ∈
            ((List.finRange q).flatMap (fun s' =>
              (List.finRange α).map (fun a' =>
                MSOFormula.imp (MSOFormula.and (MSOFormula.mem s'.val 0) (MSOFormula.letter 0 a'))
                  (MSOFormula.mem (M.delta s' a').val 1)))) := by
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨s, List.mem_finRange _, a, List.mem_finRange _, rfl⟩
        have hstep := htr _ hmem_tr
        simp only [evalMSO, envUpdate, so', s.isLt, (M.delta s a).isLt, dite_true] at hstep
        have hnext := hstep ⟨hprev, hilt, rfl⟩
        have hst : M.stateAt w (i + 1) = M.delta s a := by simp [DFA.stateAt, hilt, s, a]
        rwa [hst]
    -- Now use `haccept` + `hdisj` at position `w.length`!
    have hacc_last := haccept ⟨w.length, Nat.lt_succ_self _⟩ (by simp [evalMSO, envUpdate])
    rw [evalMSO_bigOr] at hacc_last
    obtain ⟨φ, hφ, hev⟩ := hacc_last
    simp only [List.mem_map] at hφ
    obtain ⟨s, _, rfl⟩ := hφ
    cases hs_acc : M.accept s with
    | false => simp [hs_acc, evalMSO] at hev
    | true =>
      simp only [hs_acc, ite_true, evalMSO, envUpdate, so', s.isLt, dite_true] at hev
      have hactual := hrun w.length (Nat.lt_succ_self _)
      -- By `hdisj`, `s = M.stateAt w w.length`!
      have heq_s : M.stateAt w w.length = s := by
        by_cases hEq : M.stateAt w w.length = s
        · exact hEq
        · exfalso
          have hd := hdisj ⟨w.length, Nat.lt_succ_self _⟩
          rw [evalMSO_bigAnd] at hd
          have hmem_d : (if M.stateAt w w.length = s then (MSOFormula.top : MSOFormula α)
              else MSOFormula.imp (MSOFormula.mem (M.stateAt w w.length).val 0)
                (MSOFormula.neg (MSOFormula.mem s.val 0))) ∈
              ((List.finRange q).flatMap (fun s' =>
                (List.finRange q).map (fun t' =>
                  if s' = t' then (MSOFormula.top : MSOFormula α)
                  else MSOFormula.imp (MSOFormula.mem s'.val 0)
                    (MSOFormula.neg (MSOFormula.mem t'.val 0))))) := by
            simp only [List.mem_flatMap, List.mem_map]
            exact ⟨M.stateAt w w.length, List.mem_finRange _, s, List.mem_finRange _, rfl⟩
          have hd' := hd _ hmem_d
          simp only [hEq, ite_false, evalMSO, envUpdate, so', (M.stateAt w w.length).isLt, s.isLt,
            dite_true] at hd'
          exact hd' hactual hev
      unfold DFA.accepts
      rw [runFrom_eq_stateAt, heq_s]
      exact hs_acc

#print axioms dfaToEMSO_is_emso
#print axioms buchi_elgot_trakhtenbrot_dfa_to_emso

end ComplexityTheory.BuchiElgotTrakhtenbrot
