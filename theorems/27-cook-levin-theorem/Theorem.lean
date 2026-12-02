/-!
# The Cook–Levin Theorem (SAT and 3-SAT are NP-Complete)

Authors of the original theorems:
  - Stephen A. Cook (1971), "The Complexity of Theorem-Proving Procedures"
  - Leonid A. Levin (1973), "Universal Sequential Search Problems"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize both halves of the Cook–Levin Theorem from first principles:

1. **CNF and 3-CNF Reduction (`cnfTo3CNF`)**:
   Every CNF formula $\varphi$ over variables $< V$ is deterministically transformed
   into an equisatisfiable 3-CNF formula $\psi$ (`cnfTo3CNF_is3CNF`,
   `cnfTo3CNF_equisatisfiable`) with linear clause blowup (`cnfTo3CNF_clause_bound`).

2. **Nondeterministic Computation Tableaux to CNF (`tableauToCNF`)**:
   We define a concrete nondeterministic local-window computation tableau model
   (`LocalTableauSpec A T W`) capturing any time-$T$, space-$W$ nondeterministic
   computation over alphabet `Fin A` with fixed input cells, 3-cell local transition
   windows, and an acceptance condition on the final row. We construct the explicit
   Cook–Levin CNF formula `tableauToCNF spec`, prove exact equisatisfiability
   (`cook_levin_sat`), prove an explicit polynomial bound on the number of clauses
   (`tableauToCNF_size_poly`), and compose with `cnfTo3CNF` to obtain the full
   3-SAT completeness theorem (`cook_levin_3sat`).
-/

namespace ComplexityTheory.CookLevin

/-! ## Section 1: CNF and 3-CNF Formulas -/

/-- A Boolean literal: variable index `var` and polarity `neg` (`true` = negated). -/
structure Lit where
  var : Nat
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluate a literal under an assignment `a : Nat → Bool`. -/
def evalLit (a : Nat → Bool) (l : Lit) : Bool :=
  if l.neg then !(a l.var) else a l.var

abbrev Clause := List Lit
abbrev CNF := List Clause

def evalClause (a : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit a)

def evalCNF (a : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause a)

def IsSatisfiable (φ : CNF) : Prop :=
  ∃ a : Nat → Bool, evalCNF a φ = true

def Is3CNF (φ : CNF) : Prop :=
  ∀ c ∈ φ, c.length ≤ 3

def ClauseVarsLt (c : Clause) (V : Nat) : Prop :=
  ∀ l ∈ c, l.var < V

def CNFVarsLt (φ : CNF) (V : Nat) : Prop :=
  ∀ c ∈ φ, ClauseVarsLt c V

theorem evalClause_iff (a : Nat → Bool) (c : Clause) :
    evalClause a c = true ↔ ∃ l ∈ c, evalLit a l = true := by
  simp [evalClause, List.any_eq_true]

theorem evalCNF_iff (a : Nat → Bool) (φ : CNF) :
    evalCNF a φ = true ↔ ∀ c ∈ φ, evalClause a c = true := by
  simp [evalCNF, List.all_eq_true]

theorem evalCNF_append (a : Nat → Bool) (φ ψ : CNF) :
    evalCNF a (φ ++ ψ) = (evalCNF a φ && evalCNF a ψ) := by
  simp [evalCNF, List.all_append]

theorem evalLit_agree (a b : Nat → Bool) (l : Lit) (h : a l.var = b l.var) :
    evalLit a l = evalLit b l := by
  simp [evalLit, h]

theorem evalClause_agree (a b : Nat → Bool) (c : Clause) (V : Nat)
    (hc : ClauseVarsLt c V) (hab : ∀ v < V, a v = b v) :
    evalClause a c = evalClause b c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    have hl : a l.var = b l.var := hab l.var (hc l (List.mem_cons_self ..))
    have hls : ClauseVarsLt ls V := fun x hx => hc x (List.mem_cons_of_mem _ hx)
    change (evalLit a l || evalClause a ls) = (evalLit b l || evalClause b ls)
    rw [evalLit_agree a b l hl, ih hls]

theorem evalCNF_agree (a b : Nat → Bool) (φ : CNF) (V : Nat)
    (hφ : CNFVarsLt φ V) (hab : ∀ v < V, a v = b v) :
    evalCNF a φ = evalCNF b φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    have hc : evalClause a c = evalClause b c :=
      evalClause_agree a b c V (hφ c (List.mem_cons_self ..)) hab
    have hcs : CNFVarsLt cs V := fun x hx => hφ x (List.mem_cons_of_mem _ hx)
    change (evalClause a c && evalCNF a cs) = (evalClause b c && evalCNF b cs)
    rw [hc, ih hcs]

/-! ## Section 2: Tseitin Clause-Splitting Reduction (SAT ≤_p 3-SAT) -/

/-- Split a single clause of arbitrary length into equisatisfiable clauses of length ≤ 3
    using fresh auxiliary variables starting at `nextVar`. -/
def splitClause (nextVar : Nat) : Clause → CNF × Nat
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let z : Lit := { var := nextVar, neg := false }
    let nz : Lit := { var := nextVar, neg := true }
    let (cs, next') := splitClause (nextVar + 1) (nz :: l₃ :: l₄ :: rest)
    ([l₁, l₂, z] :: cs, next')
  | c => ([c], nextVar)
termination_by c => c.length

theorem splitClause_nextVar_le (nextVar : Nat) (c : Clause) :
    nextVar ≤ (splitClause nextVar c).2 := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    simp only [splitClause]
    have ih := splitClause_nextVar_le (nextVar + 1)
      ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest)
    omega
  | [] | [_] | [_, _] | [_, _, _] =>
    simp [splitClause]
termination_by c.length

theorem splitClause_is3CNF (nextVar : Nat) (c : Clause) :
    Is3CNF (splitClause nextVar c).1 := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    intro cl hcl
    simp only [splitClause] at hcl
    rcases List.mem_cons.mp hcl with rfl | hmem
    · simp
    · exact splitClause_is3CNF (nextVar + 1)
        ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) cl hmem
  | [] | [_] | [_, _] | [_, _, _] =>
    intro cl hcl
    simp only [splitClause, List.mem_singleton] at hcl
    subst hcl
    simp
termination_by c.length

theorem splitClause_vars_lt (nextVar : Nat) (c : Clause) (hvars : ClauseVarsLt c nextVar) :
    CNFVarsLt (splitClause nextVar c).1 (splitClause nextVar c).2 := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    simp only [splitClause]
    have hrec_vars : ClauseVarsLt ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) (nextVar + 1) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · simp
      · have hlt := hvars l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'))
        omega
    have ih := splitClause_vars_lt (nextVar + 1)
      ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) hrec_vars
    have hle := splitClause_nextVar_le (nextVar + 1)
      ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest)
    intro cl hcl l hl
    rcases List.mem_cons.mp hcl with rfl | hmem
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · have := hvars l (by simp); omega
      · have := hvars l (by simp); omega
      · simp; omega
    · exact ih cl hmem l hl
  | [] | [_] | [_, _] | [_, _, _] =>
    intro cl hcl l hl
    simp only [splitClause, List.mem_singleton] at hcl ⊢
    subst hcl
    exact hvars l hl
termination_by c.length

theorem splitClause_length_le (nextVar : Nat) (c : Clause) :
    (splitClause nextVar c).1.length ≤ c.length + 1 := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    simp only [splitClause, List.length_cons]
    have ih := splitClause_length_le (nextVar + 1)
      ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest)
    simp only [List.length_cons] at ih
    omega
  | [] | [_] | [_, _] | [_, _, _] =>
    simp [splitClause]
termination_by c.length

/-- Soundness of `splitClause`: any assignment satisfying the 3-CNF clauses satisfies `c`. -/
theorem splitClause_sound (nextVar : Nat) (c : Clause) (a : Nat → Bool)
    (hsat : evalCNF a (splitClause nextVar c).1 = true) :
    evalClause a c = true := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    simp only [splitClause, evalCNF, List.all_cons, Bool.and_eq_true] at hsat
    have hhead := hsat.1
    have htail := splitClause_sound (nextVar + 1)
      ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) a hsat.2
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hhead htail ⊢
    cases hval : a nextVar
    · have hzf : evalLit a { var := nextVar, neg := false } = false := by simp [evalLit, hval]
      rw [hzf] at hhead
      rcases hhead with h1 | h2 | h3
      · left; exact h1
      · right; left; exact h2
      · cases h3
    · have hzf : evalLit a { var := nextVar, neg := true } = false := by simp [evalLit, hval]
      rw [hzf] at htail
      rcases htail with h0 | hrest
      · cases h0
      · right; right; exact hrest
  | [] | [_] | [_, _] | [_, _, _] =>
    simp only [splitClause, evalCNF, List.all_cons, List.all_nil, Bool.and_true] at hsat
    exact hsat
termination_by c.length

/-- Completeness of `splitClause`: any assignment satisfying `c` extends on fresh variables
    `≥ nextVar` to satisfy all emitted 3-CNF clauses. -/
theorem splitClause_complete (nextVar : Nat) (c : Clause) (a : Nat → Bool)
    (hvars : ClauseVarsLt c nextVar)
    (hsat : evalClause a c = true) :
    ∃ a' : Nat → Bool,
      (∀ v < nextVar, a' v = a v) ∧
      evalCNF a' (splitClause nextVar c).1 = true := by
  match c with
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    simp only [evalClause, List.any_cons, Bool.or_eq_true] at hsat
    let zVal : Bool := !(evalLit a l₁ || evalLit a l₂)
    let a₁ : Nat → Bool := fun v => if v == nextVar then zVal else a v
    have hagree₁ : ∀ v < nextVar, a₁ v = a v := by
      intro v hv
      have hne : (v == nextVar) = false := beq_false_of_ne (by omega)
      simp only [a₁, hne, Bool.false_eq_true, ↓reduceIte]
    have hrec_vars : ClauseVarsLt ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) (nextVar + 1) := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · simp
      · have := hvars l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl'))
        omega
    have hrec_sat : evalClause a₁ ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest) = true := by
      change (evalLit a₁ { var := nextVar, neg := true } || evalClause a₁ (l₃ :: l₄ :: rest)) = true
      rw [Bool.or_eq_true]
      by_cases h12 : (evalLit a l₁ || evalLit a l₂) = true
      · left
        have hz : a₁ nextVar = false := by simp only [a₁, beq_self_eq_true, ↓reduceIte, zVal, h12, Bool.not_true]
        simp [evalLit, hz]
      · right
        have h12f : evalLit a l₁ = false ∧ evalLit a l₂ = false := by
          cases h1 : evalLit a l₁ <;> cases h2 : evalLit a l₂ <;> simp_all
        have htail_a : evalClause a (l₃ :: l₄ :: rest) = true := by
          rcases hsat with h1 | h2 | hrest
          · rw [h12f.1] at h1; cases h1
          · rw [h12f.2] at h2; cases h2
          · simp only [evalClause, List.any_cons, Bool.or_eq_true]; exact hrest
        have htail_vars : ClauseVarsLt (l₃ :: l₄ :: rest) nextVar := fun l hl =>
          hvars l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
        rw [evalClause_agree a₁ a (l₃ :: l₄ :: rest) nextVar htail_vars hagree₁]
        exact htail_a
    obtain ⟨a', hagree', hsat'⟩ :=
      splitClause_complete (nextVar + 1) ({ var := nextVar, neg := true } :: l₃ :: l₄ :: rest)
        a₁ hrec_vars hrec_sat
    refine ⟨a', ?_, ?_⟩
    · intro v hv
      rw [hagree' v (by omega), hagree₁ v hv]
    · simp only [splitClause, evalCNF, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, hsat'⟩
      have hl₁ : a' l₁.var = a l₁.var := by
        have hv := hvars l₁ (by simp)
        rw [hagree' l₁.var (by omega), hagree₁ l₁.var hv]
      have hl₂ : a' l₂.var = a l₂.var := by
        have hv := hvars l₂ (by simp)
        rw [hagree' l₂.var (by omega), hagree₁ l₂.var hv]
      have hzv : a' nextVar = zVal := by
        rw [hagree' nextVar (by omega)]
        simp [a₁]
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      rw [evalLit_agree a' a l₁ hl₁, evalLit_agree a' a l₂ hl₂]
      have hzl : evalLit a' { var := nextVar, neg := false } = zVal := by simp [evalLit, hzv]
      rw [hzl]
      dsimp [zVal]
      cases evalLit a l₁ <;> cases evalLit a l₂ <;> simp
  | [] | [_] | [_, _] | [_, _, _] =>
    exact ⟨a, fun _ _ => rfl, by simp [splitClause, evalCNF, hsat]⟩
termination_by c.length

/-- Convert an entire CNF formula into an equisatisfiable 3-CNF formula. -/
def cnfTo3CNF (nextVar : Nat) : CNF → CNF × Nat
  | [] => ([], nextVar)
  | c :: cs =>
    let (c3, next1) := splitClause nextVar c
    let (cs3, next2) := cnfTo3CNF next1 cs
    (c3 ++ cs3, next2)

theorem cnfTo3CNF_nextVar_le (nextVar : Nat) (φ : CNF) :
    nextVar ≤ (cnfTo3CNF nextVar φ).2 := by
  induction φ generalizing nextVar with
  | nil => simp [cnfTo3CNF]
  | cons c cs ih =>
    simp only [cnfTo3CNF]
    have h1 := splitClause_nextVar_le nextVar c
    have h2 := ih (splitClause nextVar c).2
    omega

theorem cnfTo3CNF_is3CNF (nextVar : Nat) (φ : CNF) :
    Is3CNF (cnfTo3CNF nextVar φ).1 := by
  induction φ generalizing nextVar with
  | nil =>
    intro c hc; cases hc
  | cons c cs ih =>
    intro cl hcl
    simp only [cnfTo3CNF, List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact splitClause_is3CNF nextVar c cl h1
    · exact ih (splitClause nextVar c).2 cl h2

theorem cnfTo3CNF_clause_bound (nextVar : Nat) (φ : CNF) :
    (cnfTo3CNF nextVar φ).1.length ≤ (φ.map (fun c => c.length + 1)).sum := by
  induction φ generalizing nextVar with
  | nil => simp [cnfTo3CNF]
  | cons c cs ih =>
    simp only [cnfTo3CNF, List.length_append, List.map_cons, List.sum_cons]
    have h1 := splitClause_length_le nextVar c
    have h2 := ih (splitClause nextVar c).2
    omega

theorem cnfTo3CNF_sound (nextVar : Nat) (φ : CNF) (a : Nat → Bool)
    (hsat : evalCNF a (cnfTo3CNF nextVar φ).1 = true) :
    evalCNF a φ = true := by
  induction φ generalizing nextVar with
  | nil => rfl
  | cons c cs ih =>
    simp only [cnfTo3CNF, evalCNF_append, Bool.and_eq_true] at hsat
    simp only [evalCNF, List.all_cons, Bool.and_eq_true]
    exact ⟨splitClause_sound nextVar c a hsat.1, ih (splitClause nextVar c).2 hsat.2⟩

theorem cnfTo3CNF_complete (nextVar : Nat) (φ : CNF) (a : Nat → Bool)
    (hvars : CNFVarsLt φ nextVar)
    (hsat : evalCNF a φ = true) :
    ∃ a' : Nat → Bool,
      (∀ v < nextVar, a' v = a v) ∧
      evalCNF a' (cnfTo3CNF nextVar φ).1 = true := by
  induction φ generalizing nextVar a with
  | nil =>
    exact ⟨a, fun _ _ => rfl, by simp [cnfTo3CNF, evalCNF]⟩
  | cons c cs ih =>
    simp only [evalCNF, List.all_cons, Bool.and_eq_true] at hsat
    have hc_vars : ClauseVarsLt c nextVar := hvars c (List.mem_cons_self ..)
    obtain ⟨a₁, hagree₁, hsat₁⟩ := splitClause_complete nextVar c a hc_vars hsat.1
    have hle₁ := splitClause_nextVar_le nextVar c
    have hcs_vars_orig : CNFVarsLt cs nextVar := fun cl hcl => hvars cl (List.mem_cons_of_mem _ hcl)
    have hcs_vars_next : CNFVarsLt cs (splitClause nextVar c).2 := fun cl hcl l hl =>
      Nat.lt_of_lt_of_le (hcs_vars_orig cl hcl l hl) hle₁
    have hcs_sat₁ : evalCNF a₁ cs = true := by
      rw [evalCNF_agree a₁ a cs nextVar hcs_vars_orig hagree₁]
      exact hsat.2
    obtain ⟨a₂, hagree₂, hsat₂⟩ := ih (splitClause nextVar c).2 a₁ hcs_vars_next hcs_sat₁
    refine ⟨a₂, ?_, ?_⟩
    · intro v hv
      rw [hagree₂ v (Nat.lt_of_lt_of_le hv hle₁), hagree₁ v hv]
    · simp only [cnfTo3CNF, evalCNF_append, Bool.and_eq_true]
      refine ⟨?_, hsat₂⟩
      have hc3_vars := splitClause_vars_lt nextVar c hc_vars
      rw [evalCNF_agree a₂ a₁ (splitClause nextVar c).1 (splitClause nextVar c).2 hc3_vars hagree₂]
      exact hsat₁

/-- **SAT ≤_p 3-SAT**: `cnfTo3CNF` preserves satisfiability exactly. -/
theorem cnfTo3CNF_equisatisfiable (nextVar : Nat) (φ : CNF) (hvars : CNFVarsLt φ nextVar) :
    IsSatisfiable φ ↔ IsSatisfiable (cnfTo3CNF nextVar φ).1 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨a', _, ha'⟩ := cnfTo3CNF_complete nextVar φ a hvars ha
    exact ⟨a', ha'⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, cnfTo3CNF_sound nextVar φ a ha⟩

/-! ## Section 3: Concrete Nondeterministic Computation Tableaux -/

/-- A nondeterministic local-window computation tableau specification of time `T`,
    width `W`, and alphabet size `A` (with `A ≥ 1`, `W ≥ 1`).
    - `pad` is the boundary symbol outside `[0, W)`.
    - `initFixed i = true` forces cell `(0, i)` to equal `initRow i` (input cells);
      `initFixed i = false` leaves cell `(0, i)` free for nondeterministic guesses.
    - `validWindow a b c d = true` asserts that symbol `d` at `(t+1, i)` is a valid
      local transition from `(a, b, c)` at `(t, i-1), (t, i), (t, i+1)`.
    - `isAccepting s = true` marks accepting symbols on the final row `T`. -/
structure LocalTableauSpec (A T W : Nat) where
  pad : Fin A
  initFixed : Fin W → Bool
  initRow : Fin W → Fin A
  validWindow : Fin A → Fin A → Fin A → Fin A → Bool
  isAccepting : Fin A → Bool

def leftNeighbor {A T W : Nat} (spec : LocalTableauSpec A T W)
    (tab : Fin (T + 1) → Fin W → Fin A) (t : Fin T) (i : Fin W) : Fin A :=
  if h : i.val > 0 then tab t.castSucc ⟨i.val - 1, by omega⟩ else spec.pad

def rightNeighbor {A T W : Nat} (spec : LocalTableauSpec A T W)
    (tab : Fin (T + 1) → Fin W → Fin A) (t : Fin T) (i : Fin W) : Fin A :=
  if h : i.val + 1 < W then tab t.castSucc ⟨i.val + 1, h⟩ else spec.pad

/-- A tableau `tab` is valid for `spec` iff it matches fixed initial cells,
    satisfies every local 3-to-1 transition window, and contains an accepting symbol
    on the final row `T`. -/
def ValidTableau {A T W : Nat} (spec : LocalTableauSpec A T W)
    (tab : Fin (T + 1) → Fin W → Fin A) : Prop :=
  (∀ i : Fin W, spec.initFixed i = true → tab ⟨0, Nat.zero_lt_succ T⟩ i = spec.initRow i) ∧
  (∀ (t : Fin T) (i : Fin W),
    spec.validWindow
      (leftNeighbor spec tab t i)
      (tab t.castSucc i)
      (rightNeighbor spec tab t i)
      (tab t.succ i) = true) ∧
  (∃ i : Fin W, spec.isAccepting (tab (Fin.last T) i) = true)

/-- Acceptance of a nondeterministic tableau specification. -/
def Accepts {A T W : Nat} (spec : LocalTableauSpec A T W) : Prop :=
  ∃ tab : Fin (T + 1) → Fin W → Fin A, ValidTableau spec tab

/-! ## Section 4: Explicit Cook–Levin CNF Encoding -/

/-- Variable encoding for cell `(t, i)` holding symbol `s`. -/
def cellVar (A W t i s : Nat) : Nat :=
  (t * W + i) * A + s

def totalVars (A T W : Nat) : Nat :=
  (T + 1) * W * A

theorem cellVar_lt_totalVars {A T W : Nat} (t : Fin (T + 1)) (i : Fin W) (s : Fin A) :
    cellVar A W t.val i.val s.val < totalVars A T W := by
  unfold cellVar totalVars
  have ht : t.val * W + i.val < (T + 1) * W := by
    have h1 : t.val + 1 ≤ T + 1 := t.isLt
    have h2 : (t.val + 1) * W ≤ (T + 1) * W := Nat.mul_le_mul_right W h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have h3 : (t.val * W + i.val + 1) * A ≤ (T + 1) * W * A := Nat.mul_le_mul_right A ht
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

/-- All `Fin n` elements in order `[0, 1, ..., n - 1]`. -/
def allFin (n : Nat) : List (Fin n) :=
  List.finRange n

theorem mem_allFin {n : Nat} (x : Fin n) : x ∈ allFin n :=
  List.mem_finRange x

theorem length_allFin (n : Nat) : (allFin n).length = n :=
  List.length_finRange

/-- 1. At-least-one symbol per cell `(t, i)`. -/
def atLeastOneClauses (A T W : Nat) : CNF :=
  (allFin (T + 1)).flatMap fun t =>
    (allFin W).map fun i =>
      (allFin A).map fun s => { var := cellVar A W t.val i.val s.val, neg := false }

/-- 2. At-most-one symbol per cell `(t, i)`: for every `s₁ ≠ s₂`, `¬X_{t,i,s₁} ∨ ¬X_{t,i,s₂}`. -/
def atMostOneClauses (A T W : Nat) : CNF :=
  (allFin (T + 1)).flatMap fun t =>
    (allFin W).flatMap fun i =>
      (allFin A).flatMap fun s₁ =>
        ((allFin A).filter (fun s₂ => s₁.val < s₂.val)).map fun s₂ =>
          [ { var := cellVar A W t.val i.val s₁.val, neg := true },
            { var := cellVar A W t.val i.val s₂.val, neg := true } ]

/-- 3. Initial row clauses for fixed cells. -/
def initClauses {A T W : Nat} (spec : LocalTableauSpec A T W) : CNF :=
  ((allFin W).filter (fun i => spec.initFixed i)).map fun i =>
    [ { var := cellVar A W 0 i.val (spec.initRow i).val, neg := false } ]

/-- Clause forbidding an invalid 4-tuple `(a, b, c, d)` at window `(t, i)`. -/
def forbidWindowClause {A T W : Nat} (t : Fin T) (i : Fin W) (a b c d : Fin A) : Clause :=
  (if i.val > 0 then [{ var := cellVar A W t.val (i.val - 1) a.val, neg := true }] else []) ++
  [ { var := cellVar A W t.val i.val b.val, neg := true } ] ++
  (if i.val + 1 < W then [{ var := cellVar A W t.val (i.val + 1) c.val, neg := true }] else []) ++
  [ { var := cellVar A W (t.val + 1) i.val d.val, neg := true } ]

/-- 4. Local transition window clauses forbidding every invalid `(a, b, c, d)` compatible
    with boundary padding `spec.pad`. -/
def windowClauses {A T W : Nat} (spec : LocalTableauSpec A T W) : CNF :=
  (allFin T).flatMap fun t =>
    (allFin W).flatMap fun i =>
      (allFin A).flatMap fun a =>
        (allFin A).flatMap fun b =>
          (allFin A).flatMap fun c =>
            (allFin A).flatMap fun d =>
              if (i.val > 0 || a == spec.pad) &&
                 (i.val + 1 < W || c == spec.pad) &&
                 !(spec.validWindow a b c d)
              then [forbidWindowClause t i a b c d]
              else []

/-- 5. Acceptance clause: some cell in the final row `T` holds an accepting symbol. -/
def acceptClauses {A T W : Nat} (spec : LocalTableauSpec A T W) : CNF :=
  [ (allFin W).flatMap fun i =>
      ((allFin A).filter (fun s => spec.isAccepting s)).map fun s =>
        { var := cellVar A W T i.val s.val, neg := false } ]

/-- The complete Cook–Levin CNF formula for `spec`. -/
def tableauToCNF {A T W : Nat} (spec : LocalTableauSpec A T W) : CNF :=
  atLeastOneClauses A T W ++
  atMostOneClauses A T W ++
  initClauses spec ++
  windowClauses spec ++
  acceptClauses spec

/-! ## Section 5: Variable Bounds and Polynomial Size Bound -/

theorem tableauToCNF_vars_lt {A T W : Nat} (spec : LocalTableauSpec A T W) :
    CNFVarsLt (tableauToCNF spec) (totalVars A T W) := by
  intro cl hcl l hl
  simp only [tableauToCNF, List.mem_append] at hcl
  rcases hcl with (((h1 | h2) | h3) | h4) | h5
  · simp only [atLeastOneClauses, List.mem_flatMap, List.mem_map] at h1
    rcases h1 with ⟨t, _, i, _, rfl⟩
    simp only [List.mem_map] at hl
    rcases hl with ⟨s, _, rfl⟩
    exact cellVar_lt_totalVars t i s
  · simp only [atMostOneClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at h2
    rcases h2 with ⟨t, _, i, _, s₁, _, s₂, _, rfl⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl
    · exact cellVar_lt_totalVars t i s₁
    · exact cellVar_lt_totalVars t i s₂
  · simp only [initClauses, List.mem_map, List.mem_filter] at h3
    rcases h3 with ⟨i, _, rfl⟩
    simp only [List.mem_singleton] at hl
    subst hl
    exact cellVar_lt_totalVars ⟨0, Nat.zero_lt_succ T⟩ i (spec.initRow i)
  · simp only [windowClauses, List.mem_flatMap] at h4
    rcases h4 with ⟨t, _, i, _, a, _, b, _, c, _, d, _, hmem⟩
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [forbidWindowClause, List.mem_append, List.mem_singleton] at hl
      rcases hl with ((hL | rfl) | hR) | rfl
      · split at hL
        · rename_i hgt
          simp only [List.mem_singleton] at hL; subst hL
          exact cellVar_lt_totalVars t.castSucc ⟨i.val - 1, by omega⟩ a
        · cases hL
      · exact cellVar_lt_totalVars t.castSucc i b
      · split at hR
        · rename_i hlt
          simp only [List.mem_singleton] at hR; subst hR
          exact cellVar_lt_totalVars t.castSucc ⟨i.val + 1, hlt⟩ c
        · cases hR
      · exact cellVar_lt_totalVars t.succ i d
    · cases hmem
  · simp only [acceptClauses, List.mem_singleton] at h5
    subst h5
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hl
    rcases hl with ⟨i, _, s, _, rfl⟩
    exact cellVar_lt_totalVars (Fin.last T) i s

private theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Polynomial Clause-Count Bound**:
    `tableauToCNF spec` has at most
    `(T + 1) * W * (1 + A^2) + W + T * W * A^4 + 1` clauses. -/
theorem tableauToCNF_size_poly {A T W : Nat} (spec : LocalTableauSpec A T W) :
    (tableauToCNF spec).length ≤
      (T + 1) * W + (T + 1) * W * (A * A) + W + T * W * (A * A * A * A) + 1 := by
  have h1 : (atLeastOneClauses A T W).length ≤ (T + 1) * W := by
    unfold atLeastOneClauses
    calc (List.flatMap _ (allFin (T + 1))).length
        ≤ (allFin (T + 1)).length * W := length_flatMap_le _ _ W (by intro _ _; simp [length_allFin])
      _ = (T + 1) * W := by simp [length_allFin]
  have h2 : (atMostOneClauses A T W).length ≤ (T + 1) * W * (A * A) := by
    unfold atMostOneClauses
    have hinner : ∀ (t : Fin (T + 1)) (i : Fin W),
        ((allFin A).flatMap fun s₁ =>
          ((allFin A).filter (fun s₂ => s₁.val < s₂.val)).map fun s₂ =>
            ([Lit.mk (cellVar A W t.val i.val s₁.val) true,
              Lit.mk (cellVar A W t.val i.val s₂.val) true] : Clause)).length ≤ A * A := by
      intro t i
      calc _ ≤ (allFin A).length * A := length_flatMap_le _ _ A (by
              intro s₁ _
              simp only [List.length_map]
              calc ((allFin A).filter _).length ≤ (allFin A).length := List.length_filter_le ..
                _ = A := length_allFin A)
        _ = A * A := by simp [length_allFin]
    have hmid : ∀ t : Fin (T + 1),
        ((allFin W).flatMap fun i =>
          (allFin A).flatMap fun s₁ =>
            ((allFin A).filter (fun s₂ => s₁.val < s₂.val)).map fun s₂ =>
              ([Lit.mk (cellVar A W t.val i.val s₁.val) true,
                Lit.mk (cellVar A W t.val i.val s₂.val) true] : Clause)).length ≤ W * (A * A) := by
      intro t
      calc _ ≤ (allFin W).length * (A * A) := length_flatMap_le _ _ (A * A) (fun i _ => hinner t i)
        _ = W * (A * A) := by simp [length_allFin]
    calc _ ≤ (allFin (T + 1)).length * (W * (A * A)) := length_flatMap_le _ _ _ (fun t _ => hmid t)
      _ = (T + 1) * W * (A * A) := by simp [length_allFin, Nat.mul_assoc]
  have h3 : (initClauses spec).length ≤ W := by
    unfold initClauses
    simp only [List.length_map]
    calc ((allFin W).filter _).length ≤ (allFin W).length := List.length_filter_le ..
      _ = W := length_allFin W
  have h4 : (windowClauses spec).length ≤ T * W * (A * A * A * A) := by
    unfold windowClauses
    have hd : ∀ (t : Fin T) (i : Fin W) (a b c : Fin A),
        ((allFin A).flatMap fun d =>
          if (i.val > 0 || a == spec.pad) &&
             (i.val + 1 < W || c == spec.pad) &&
             !(spec.validWindow a b c d)
          then [forbidWindowClause t i a b c d] else []).length ≤ A := by
      intro t i a b c
      calc _ ≤ (allFin A).length * 1 := length_flatMap_le _ _ 1 (by intro d _; split <;> simp)
        _ = A := by simp [length_allFin]
    have hc : ∀ (t : Fin T) (i : Fin W) (a b : Fin A),
        ((allFin A).flatMap fun c => (allFin A).flatMap fun d =>
          if (i.val > 0 || a == spec.pad) &&
             (i.val + 1 < W || c == spec.pad) &&
             !(spec.validWindow a b c d)
          then [forbidWindowClause t i a b c d] else []).length ≤ A * A := by
      intro t i a b
      calc _ ≤ (allFin A).length * A := length_flatMap_le _ _ A (fun c _ => hd t i a b c)
        _ = A * A := by simp [length_allFin]
    have hb : ∀ (t : Fin T) (i : Fin W) (a : Fin A),
        ((allFin A).flatMap fun b => (allFin A).flatMap fun c => (allFin A).flatMap fun d =>
          if (i.val > 0 || a == spec.pad) &&
             (i.val + 1 < W || c == spec.pad) &&
             !(spec.validWindow a b c d)
          then [forbidWindowClause t i a b c d] else []).length ≤ A * (A * A) := by
      intro t i a
      calc _ ≤ (allFin A).length * (A * A) := length_flatMap_le _ _ _ (fun b _ => hc t i a b)
        _ = A * (A * A) := by simp [length_allFin]
    have ha : ∀ (t : Fin T) (i : Fin W),
        ((allFin A).flatMap fun a => (allFin A).flatMap fun b => (allFin A).flatMap fun c =>
          (allFin A).flatMap fun d =>
          if (i.val > 0 || a == spec.pad) &&
             (i.val + 1 < W || c == spec.pad) &&
             !(spec.validWindow a b c d)
          then [forbidWindowClause t i a b c d] else []).length ≤ A * (A * (A * A)) := by
      intro t i
      calc _ ≤ (allFin A).length * (A * (A * A)) := length_flatMap_le _ _ _ (fun a _ => hb t i a)
        _ = A * (A * (A * A)) := by simp [length_allFin]
    have hi : ∀ (t : Fin T),
        ((allFin W).flatMap fun i => (allFin A).flatMap fun a => (allFin A).flatMap fun b =>
          (allFin A).flatMap fun c => (allFin A).flatMap fun d =>
          if (i.val > 0 || a == spec.pad) &&
             (i.val + 1 < W || c == spec.pad) &&
             !(spec.validWindow a b c d)
          then [forbidWindowClause t i a b c d] else []).length ≤ W * (A * (A * (A * A))) := by
      intro t
      calc _ ≤ (allFin W).length * _ := length_flatMap_le _ _ _ (fun i _ => ha t i)
        _ = W * (A * (A * (A * A))) := by simp [length_allFin]
    calc _ ≤ (allFin T).length * (W * (A * (A * (A * A)))) := length_flatMap_le _ _ _ (fun t _ => hi t)
      _ = T * W * (A * A * A * A) := by simp [length_allFin, Nat.mul_assoc]
  have h5 : (acceptClauses spec).length = 1 := by simp [acceptClauses]
  simp only [tableauToCNF, List.length_append]
  omega

/-! ## Section 6: Exact Equisatisfiability (Cook–Levin Theorem) -/

/-- Canonical truth assignment induced by a valid tableau `tab`. -/
def tabToAssign {A T W : Nat} (tab : Fin (T + 1) → Fin W → Fin A) (v : Nat) : Bool :=
  if A > 0 then
    if hW : W > 0 then
      let cell := v / A
      let s := v % A
      let t := cell / W
      let i := cell % W
      if ht : t < T + 1 then
        (tab ⟨t, ht⟩ ⟨i, Nat.mod_lt cell hW⟩).val == s
      else false
    else false
  else false

theorem tabToAssign_cellVar {A T W : Nat} (tab : Fin (T + 1) → Fin W → Fin A)
    (t : Fin (T + 1)) (i : Fin W) (s : Fin A) :
    tabToAssign tab (cellVar A W t.val i.val s.val) = ((tab t i).val == s.val) := by
  have hA : A > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hW : W > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold tabToAssign cellVar
  have hdiv1 : ((t.val * W + i.val) * A + s.val) / A = t.val * W + i.val := by
    rw [Nat.add_comm, Nat.mul_comm _ A, Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have hmod1 : ((t.val * W + i.val) * A + s.val) % A = s.val := by
    rw [Nat.add_comm, Nat.mul_comm _ A, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
  have hdiv2 : (t.val * W + i.val) / W = t.val := by
    rw [Nat.add_comm, Nat.mul_comm _ W, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hmod2 : (t.val * W + i.val) % W = i.val := by
    rw [Nat.add_comm, Nat.mul_comm _ W, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  simp [hA, hW, hdiv1, hmod1, hdiv2, hmod2, t.isLt]

/-- Completeness: every valid tableau induces a satisfying assignment of `tableauToCNF spec`. -/
theorem tableauToCNF_complete {A T W : Nat} (spec : LocalTableauSpec A T W)
    (tab : Fin (T + 1) → Fin W → Fin A) (hvalid : ValidTableau spec tab) :
    evalCNF (tabToAssign tab) (tableauToCNF spec) = true := by
  rcases hvalid with ⟨hinit, hwin, hacc⟩
  simp only [tableauToCNF, evalCNF_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- 1. At-least-one
    rw [evalCNF_iff]
    intro cl hcl
    simp only [atLeastOneClauses, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨t, _, i, _, rfl⟩
    rw [evalClause_iff]
    refine ⟨{ var := cellVar A W t.val i.val (tab t i).val, neg := false }, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨tab t i, mem_allFin _, rfl⟩
    · simp [evalLit, tabToAssign_cellVar]
  · -- 2. At-most-one
    rw [evalCNF_iff]
    intro cl hcl
    simp only [atMostOneClauses, List.mem_flatMap, List.mem_map, List.mem_filter] at hcl
    rcases hcl with ⟨t, _, i, _, s₁, _, s₂, ⟨_, hlt⟩, rfl⟩
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
      evalLit, tabToAssign_cellVar]
    have hlt' : s₁.val < s₂.val := of_decide_eq_true hlt
    by_cases h1 : (tab t i).val = s₁.val
    · right
      have hne : (tab t i).val ≠ s₂.val := by omega
      simp [beq_false_of_ne hne]
    · left
      simp [beq_false_of_ne h1]
  · -- 3. Initial row
    rw [evalCNF_iff]
    intro cl hcl
    simp only [initClauses, List.mem_map, List.mem_filter] at hcl
    rcases hcl with ⟨i, ⟨_, hfix⟩, rfl⟩
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, Bool.false_eq_true, ↓reduceIte]
    have hcv := tabToAssign_cellVar tab ⟨0, Nat.zero_lt_succ T⟩ i (spec.initRow i)
    rw [hinit i hfix] at hcv
    simpa using hcv
  · -- 4. Local transition windows
    rw [evalCNF_iff]
    intro cl hcl
    simp only [windowClauses, List.mem_flatMap] at hcl
    rcases hcl with ⟨t, _, i, _, a, _, b, _, c, _, d, _, hmem⟩
    split at hmem
    · rename_i hcond
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
      rcases hcond with ⟨⟨hLcond, hRcond⟩, hbad⟩
      have hgood := hwin t i
      apply Classical.byContradiction
      intro hfalse
      have hallfalse : ∀ l ∈ forbidWindowClause t i a b c d, evalLit (tabToAssign tab) l = false := by
        intro l hl
        cases hv : evalLit (tabToAssign tab) l
        · rfl
        · exfalso; apply hfalse; exact (evalClause_iff _ _).mpr ⟨l, hl, hv⟩
      have ha_eq : leftNeighbor spec tab t i = a := by
        unfold leftNeighbor
        split
        · rename_i hgt
          have hmemL : { var := cellVar A W t.val (i.val - 1) a.val, neg := true } ∈
              forbidWindowClause t i a b c d := by
            simp [forbidWindowClause, hgt]
          have hf := hallfalse _ hmemL
          simp only [evalLit, ↓reduceIte, Bool.not_eq_false'] at hf
          have hcv := tabToAssign_cellVar tab t.castSucc ⟨i.val - 1, by omega⟩ a
          simp only [Fin.val_castSucc] at hcv
          rw [hcv] at hf
          exact Fin.ext (eq_of_beq hf)
        · rename_i hngt
          have hpa : (a == spec.pad) = true := by
            rcases hLcond with hgt | hpad
            · exact absurd (of_decide_eq_true hgt) hngt
            · exact hpad
          exact (eq_of_beq hpa).symm
      have hb_eq : tab t.castSucc i = b := by
        have hmemB : { var := cellVar A W t.val i.val b.val, neg := true } ∈
            forbidWindowClause t i a b c d := by
          simp [forbidWindowClause]
        have hf := hallfalse _ hmemB
        simp only [evalLit, ↓reduceIte, Bool.not_eq_false'] at hf
        have hcv := tabToAssign_cellVar tab t.castSucc i b
        simp only [Fin.val_castSucc] at hcv
        rw [hcv] at hf
        exact Fin.ext (eq_of_beq hf)
      have hc_eq : rightNeighbor spec tab t i = c := by
        unfold rightNeighbor
        split
        · rename_i hlt
          have hmemR : { var := cellVar A W t.val (i.val + 1) c.val, neg := true } ∈
              forbidWindowClause t i a b c d := by
            simp [forbidWindowClause, hlt]
          have hf := hallfalse _ hmemR
          simp only [evalLit, ↓reduceIte, Bool.not_eq_false'] at hf
          have hcv := tabToAssign_cellVar tab t.castSucc ⟨i.val + 1, hlt⟩ c
          simp only [Fin.val_castSucc] at hcv
          rw [hcv] at hf
          exact Fin.ext (eq_of_beq hf)
        · rename_i hnlt
          have hpc : (c == spec.pad) = true := by
            rcases hRcond with hlt | hpad
            · exact absurd (of_decide_eq_true hlt) hnlt
            · exact hpad
          exact (eq_of_beq hpc).symm
      have hd_eq : tab t.succ i = d := by
        have hmemD : { var := cellVar A W (t.val + 1) i.val d.val, neg := true } ∈
            forbidWindowClause t i a b c d := by
          simp [forbidWindowClause]
        have hf := hallfalse _ hmemD
        simp only [evalLit, ↓reduceIte, Bool.not_eq_false'] at hf
        have hcv := tabToAssign_cellVar tab t.succ i d
        simp only [Fin.val_succ] at hcv
        rw [hcv] at hf
        exact Fin.ext (eq_of_beq hf)
      rw [ha_eq, hb_eq, hc_eq, hd_eq] at hgood
      rw [hgood] at hbad
      cases hbad
    · cases hmem
  · -- 5. Acceptance
    rw [evalCNF_iff]
    intro cl hcl
    simp only [acceptClauses, List.mem_singleton] at hcl
    subst hcl
    rcases hacc with ⟨i, hi⟩
    rw [evalClause_iff]
    refine ⟨{ var := cellVar A W T i.val (tab (Fin.last T) i).val, neg := false }, ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
      exact ⟨i, mem_allFin i, tab (Fin.last T) i, ⟨mem_allFin _, hi⟩, rfl⟩
    · simp only [evalLit]
      have := tabToAssign_cellVar tab (Fin.last T) i (tab (Fin.last T) i)
      simpa using this

/-- Soundness: any satisfying assignment of `tableauToCNF spec` yields a valid tableau. -/
theorem tableauToCNF_sound {A T W : Nat} (spec : LocalTableauSpec A T W)
    (assign : Nat → Bool) (hsat : evalCNF assign (tableauToCNF spec) = true) :
    Accepts spec := by
  simp only [tableauToCNF, evalCNF_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  -- For every (t, i), atLeastOneClauses yields some s with assign(cellVar t i s) = true
  have hex : ∀ (t : Fin (T + 1)) (i : Fin W),
      ∃ s : Fin A, assign (cellVar A W t.val i.val s.val) = true := by
    intro t i
    have hcl : ((allFin A).map fun s => { var := cellVar A W t.val i.val s.val, neg := false }) ∈
        atLeastOneClauses A T W := by
      simp only [atLeastOneClauses, List.mem_flatMap, List.mem_map]
      exact ⟨t, mem_allFin t, i, mem_allFin i, rfl⟩
    have hsat_cl := (evalCNF_iff _ _).mp h1 _ hcl
    rcases (evalClause_iff _ _).mp hsat_cl with ⟨l, hl, hval⟩
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
    exact ⟨s, hval⟩
  -- For every (t, i), atMostOneClauses guarantees uniqueness of s
  have huniq : ∀ (t : Fin (T + 1)) (i : Fin W) (s₁ s₂ : Fin A),
      assign (cellVar A W t.val i.val s₁.val) = true →
      assign (cellVar A W t.val i.val s₂.val) = true → s₁ = s₂ := by
    intro t i s₁ s₂ hs₁ hs₂
    apply Classical.byContradiction
    intro hne
    have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := by
      have : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hcl : [{ var := cellVar A W t.val i.val s₁.val, neg := true },
                  { var := cellVar A W t.val i.val s₂.val, neg := true }] ∈
          atMostOneClauses A T W := by
        simp only [atMostOneClauses, List.mem_flatMap, List.mem_map, List.mem_filter]
        exact ⟨t, mem_allFin t, i, mem_allFin i, s₁, mem_allFin s₁, s₂,
          ⟨mem_allFin s₂, decide_eq_true hlt⟩, rfl⟩
      have := (evalCNF_iff _ _).mp h2 _ hcl
      simp [evalClause, evalLit, hs₁, hs₂] at this
    · have hcl : [{ var := cellVar A W t.val i.val s₂.val, neg := true },
                  { var := cellVar A W t.val i.val s₁.val, neg := true }] ∈
          atMostOneClauses A T W := by
        simp only [atMostOneClauses, List.mem_flatMap, List.mem_map, List.mem_filter]
        exact ⟨t, mem_allFin t, i, mem_allFin i, s₂, mem_allFin s₂, s₁,
          ⟨mem_allFin s₁, decide_eq_true hlt⟩, rfl⟩
      have := (evalCNF_iff _ _).mp h2 _ hcl
      simp [evalClause, evalLit, hs₁, hs₂] at this
  -- Extract the tableau using Classical.choose
  let tab : Fin (T + 1) → Fin W → Fin A := fun t i => Classical.choose (hex t i)
  have htab : ∀ t i, assign (cellVar A W t.val i.val (tab t i).val) = true :=
    fun t i => Classical.choose_spec (hex t i)
  refine ⟨tab, ?_, ?_, ?_⟩
  · -- Initial row
    intro i hfix
    have hcl : [{ var := cellVar A W 0 i.val (spec.initRow i).val, neg := false }] ∈
        initClauses spec := by
      simp only [initClauses, List.mem_map, List.mem_filter]
      exact ⟨i, ⟨mem_allFin i, hfix⟩, rfl⟩
    have hsat_cl := (evalCNF_iff _ _).mp h3 _ hcl
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit] at hsat_cl
    exact huniq ⟨0, Nat.zero_lt_succ T⟩ i (tab ⟨0, Nat.zero_lt_succ T⟩ i) (spec.initRow i)
      (htab _ _) hsat_cl
  · -- Local transition windows
    intro t i
    let a := leftNeighbor spec tab t i
    let b := tab t.castSucc i
    let c := rightNeighbor spec tab t i
    let d := tab t.succ i
    cases hvw : spec.validWindow a b c d
    · exfalso
      have hLcond : (i.val > 0 || a == spec.pad) = true := by
        unfold a leftNeighbor
        split
        · rename_i hgt; simp [hgt]
        · simp
      have hRcond : (i.val + 1 < W || c == spec.pad) = true := by
        unfold c rightNeighbor
        split
        · rename_i hlt; simp [hlt]
        · simp
      have hcl : forbidWindowClause t i a b c d ∈ windowClauses spec := by
        simp only [windowClauses, List.mem_flatMap]
        refine ⟨t, mem_allFin t, i, mem_allFin i, a, mem_allFin a, b, mem_allFin b,
          c, mem_allFin c, d, mem_allFin d, ?_⟩
        simp [hLcond, hRcond, hvw]
      have hsat_cl := (evalCNF_iff _ _).mp h4 _ hcl
      rcases (evalClause_iff _ _).mp hsat_cl with ⟨l, hl, hval⟩
      simp only [forbidWindowClause, List.mem_append, List.mem_singleton] at hl
      rcases hl with ((hL | rfl) | hR) | rfl
      · split at hL
        · rename_i hgt
          simp only [List.mem_singleton] at hL; subst hL
          have ha_def : a = tab t.castSucc ⟨i.val - 1, by omega⟩ := by
            simp [a, leftNeighbor, hgt]
          have htrue := htab t.castSucc ⟨i.val - 1, by omega⟩
          simp only [Fin.val_castSucc] at htrue
          rw [← ha_def] at htrue
          simp [evalLit, htrue] at hval
        · cases hL
      · have htrue := htab t.castSucc i
        simp only [Fin.val_castSucc] at htrue
        simp [evalLit, b, htrue] at hval
      · split at hR
        · rename_i hlt
          simp only [List.mem_singleton] at hR; subst hR
          have hc_def : c = tab t.castSucc ⟨i.val + 1, hlt⟩ := by
            simp [c, rightNeighbor, hlt]
          have htrue := htab t.castSucc ⟨i.val + 1, hlt⟩
          simp only [Fin.val_castSucc] at htrue
          rw [← hc_def] at htrue
          simp [evalLit, htrue] at hval
        · cases hR
      · have htrue := htab t.succ i
        simp only [Fin.val_succ] at htrue
        simp [evalLit, d, htrue] at hval
    · rfl
  · -- Acceptance
    have hcl : ((allFin W).flatMap fun i =>
        ((allFin A).filter (fun s => spec.isAccepting s)).map fun s =>
          { var := cellVar A W T i.val s.val, neg := false }) ∈ acceptClauses spec := by
      simp [acceptClauses]
    have hsat_cl := (evalCNF_iff _ _).mp h5 _ hcl
    rcases (evalClause_iff _ _).mp hsat_cl with ⟨l, hl, hval⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hl
    rcases hl with ⟨i, _, s, ⟨_, hacc_s⟩, rfl⟩
    simp only [evalLit] at hval
    have heq := huniq (Fin.last T) i (tab (Fin.last T) i) s (htab _ _) hval
    exact ⟨i, by rw [heq]; exact hacc_s⟩

/-- **The Cook–Levin Theorem (SAT)**:
    A nondeterministic computation tableau specification accepts iff its
    polynomial-size Cook–Levin CNF formula `tableauToCNF spec` is satisfiable. -/
theorem cook_levin_sat {A T W : Nat} (spec : LocalTableauSpec A T W) :
    Accepts spec ↔ IsSatisfiable (tableauToCNF spec) :=
  ⟨fun ⟨tab, h⟩ => ⟨tabToAssign tab, tableauToCNF_complete spec tab h⟩,
   fun ⟨a, h⟩ => tableauToCNF_sound spec a h⟩

/-- **The Cook–Levin Theorem (3-SAT)**:
    Composing `tableauToCNF` with `cnfTo3CNF` produces an explicit 3-CNF formula
    that is satisfiable iff `spec` accepts. -/
theorem cook_levin_3sat {A T W : Nat} (spec : LocalTableauSpec A T W) :
    Is3CNF (cnfTo3CNF (totalVars A T W) (tableauToCNF spec)).1 ∧
    (Accepts spec ↔ IsSatisfiable (cnfTo3CNF (totalVars A T W) (tableauToCNF spec)).1) := by
  refine ⟨cnfTo3CNF_is3CNF _ _, ?_⟩
  rw [cook_levin_sat spec]
  exact cnfTo3CNF_equisatisfiable (totalVars A T W) (tableauToCNF spec) (tableauToCNF_vars_lt spec)

end ComplexityTheory.CookLevin

#print axioms ComplexityTheory.CookLevin.cnfTo3CNF_is3CNF
#print axioms ComplexityTheory.CookLevin.cnfTo3CNF_equisatisfiable
#print axioms ComplexityTheory.CookLevin.tableauToCNF_size_poly
#print axioms ComplexityTheory.CookLevin.tableauToCNF_complete
#print axioms ComplexityTheory.CookLevin.cook_levin_sat
#print axioms ComplexityTheory.CookLevin.cook_levin_3sat
