/-!
# Theorem 197: DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution

## Formalized Results
1. `resTree_sound`: Every valid tree-like resolution derivation `T` from CNF `F` is semantically
   sound (`evalCNF α F = true → evalClause α T.clause = true`); in particular, any refutation
   (`T.clause = []`) certifies unsatisfiability of `F`.
2. `dpll_sound`: If `dpll vars F = some α`, then `evalCNF α F = true` (DPLL returns a valid
   satisfying assignment).
3. `dpll_unsat_extracts_resolution`: Whenever all variables of `F` lie in `vars` and
   `dpll vars F = none`, we explicitly construct a valid tree-like resolution refutation `T`
   of `F` (`T.valid F ∧ T.clause = []`).
4. `dpll_complete_iff_sat`: For any CNF `F` over `vars`, `dpll vars F = none` if and only if
   `F` is unsatisfiable (and if and only if `F` admits a tree-like resolution refutation).
-/

namespace ComplexityTheory.DPLLResolution

/-! ### Part 1: Propositional CNF Formulas & Assignments -/

/-- A propositional literal `(v, b)`: positive `x_v` if `b = true`, negative `¬x_v` if `b = false`. -/
abbrev Lit := Nat × Bool

/-- Negate a literal. -/
def negLit (l : Lit) : Lit := (l.1, !l.2)

/-- A clause is a disjunction of literals; a CNF is a conjunction of clauses. -/
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

/-- Evaluate a literal under assignment `α`. -/
def evalLit (α : Assign) (l : Lit) : Bool :=
  if l.2 then α l.1 else !α l.1

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (α : Assign) (C : Clause) : Bool :=
  C.any (evalLit α)

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCNF (α : Assign) (F : CNF) : Bool :=
  F.all (evalClause α)

/-- Update assignment `α` at variable `v` to value `b`. -/
def setVar (α : Assign) (v : Nat) (b : Bool) : Assign :=
  fun u => if u = v then b else α u

/-- Remove all occurrences of literal `l` from clause `C`. -/
def removeLit (l : Lit) (C : Clause) : Clause :=
  C.filter (fun x => decide (x ≠ l))

/-- Simplify CNF `F` under the unit assignment `v := b`:
    drop clauses satisfied by `(v, b)` and remove the falsified literal `(v, !b)` from remaining clauses. -/
def restrictCNF (v : Nat) (b : Bool) (F : CNF) : CNF :=
  (F.filter (fun C => !(C.contains (v, b)))).map (removeLit (v, !b))

private theorem evalLit_negLit (α : Assign) (l : Lit) :
    evalLit α (negLit l) = !evalLit α l := by
  cases l with
  | mk v b => cases b <;> simp [negLit, evalLit]

private theorem evalClause_iff (α : Assign) (C : Clause) :
    evalClause α C = true ↔ ∃ l ∈ C, evalLit α l = true := by
  simp [evalClause, List.any_eq_true]

private theorem evalCNF_iff (α : Assign) (F : CNF) :
    evalCNF α F = true ↔ ∀ C ∈ F, evalClause α C = true := by
  simp [evalCNF, List.all_eq_true]

private theorem evalClause_removeLit (α : Assign) (l : Lit) (C : Clause) (hl : evalLit α l = false) :
    evalClause α (removeLit l C) = evalClause α C := by
  unfold removeLit
  induction C with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, evalClause, List.any_cons] at ih ⊢
    by_cases h : a = l
    · subst h
      simp only [ne_eq, not_true_eq_false, decide_false, hl, Bool.false_or]
      exact ih
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true, List.any_cons, ih]

private theorem evalCNF_restrict (α : Assign) (v : Nat) (b : Bool) (F : CNF) (hα : α v = b) :
    evalCNF α (restrictCNF v b F) = evalCNF α F := by
  unfold restrictCNF
  induction F with
  | nil => rfl
  | cons C rest ih =>
    simp only [List.filter_cons, evalCNF, List.all_cons] at ih ⊢
    have hsat_lit : evalLit α (v, b) = true := by cases b <;> simp [evalLit, hα]
    have hfals_lit : evalLit α (v, !b) = false := by cases b <;> simp [evalLit, hα]
    by_cases hmem : C.contains (v, b) = true
    · have hCmem : (v, b) ∈ C := List.contains_iff_mem.mp hmem
      have hCsat : evalClause α C = true := (evalClause_iff α C).mpr ⟨(v, b), hCmem, hsat_lit⟩
      simp only [hmem, Bool.not_true, Bool.false_eq_true, ite_false, hCsat, Bool.true_and]
      exact ih
    · have hnot : C.contains (v, b) = false := by cases h : C.contains (v, b) <;> simp_all
      simp only [hnot, Bool.not_false, ite_true, List.map_cons, List.all_cons]
      rw [evalClause_removeLit α (v, !b) C hfals_lit, ih]

/-! ### Part 2: Tree-Like Resolution Proofs & Soundness -/

/-- A tree-like resolution derivation tree. -/
inductive ResTree where
  | axiom_ : Clause → ResTree
  | resolve : Nat → ResTree → ResTree → ResTree

/-- Derived clause at the root of a resolution tree. -/
def ResTree.clause : ResTree → Clause
  | ResTree.axiom_ C => C
  | ResTree.resolve v tPos tNeg =>
      removeLit (v, true) tPos.clause ++ removeLit (v, false) tNeg.clause

/-- Validity of a resolution tree with respect to CNF `F`:
    every leaf clause belongs to `F`. -/
def ResTree.valid (F : CNF) : ResTree → Prop
  | ResTree.axiom_ C => C ∈ F
  | ResTree.resolve _ tPos tNeg => tPos.valid F ∧ tNeg.valid F

/-- **Theorem 197a (Soundness of Tree-Like Resolution)**:
    Every valid resolution tree `T` over `F` derives a clause implied by `F`.
    In particular, if `T.clause = []`, then `F` is unsatisfiable. -/
theorem resTree_sound (F : CNF) (T : ResTree) (hv : T.valid F) (α : Assign)
    (hF : evalCNF α F = true) : evalClause α T.clause = true := by
  induction T with
  | axiom_ C =>
    exact (evalCNF_iff α F).mp hF C hv
  | resolve v tPos tNeg ihPos ihNeg =>
    have h1 := ihPos hv.1
    have h2 := ihNeg hv.2
    simp only [ResTree.clause, evalClause, List.any_append, Bool.or_eq_true]
    cases hv_val : α v
    · left
      have hf : evalLit α (v, true) = false := by simp [evalLit, hv_val]
      change evalClause α (removeLit (v, true) tPos.clause) = true
      rw [evalClause_removeLit α (v, true) tPos.clause hf]
      exact h1
    · right
      have hf : evalLit α (v, false) = false := by simp [evalLit, hv_val]
      change evalClause α (removeLit (v, false) tNeg.clause) = true
      rw [evalClause_removeLit α (v, false) tNeg.clause hf]
      exact h2

theorem resTree_refutation_implies_unsat (F : CNF) (T : ResTree) (hv : T.valid F)
    (hempty : T.clause = []) : ∀ α : Assign, evalCNF α F = false := by
  intro α
  cases h : evalCNF α F
  · rfl
  · exfalso
    have hc := resTree_sound F T hv α h
    rw [hempty] at hc
    simp [evalClause] at hc

/-! ### Part 3: Lifting Resolution Trees Across Restrictions -/

/-- Lift a resolution tree `T` valid for `restrictCNF v b F` to a resolution tree `T'` valid for `F`
    whose derived clause satisfies `∀ l ∈ T'.clause, l ∈ T.clause ∨ l = (v, !b)`. -/
private theorem lift_resolution_restrict (F : CNF) (v : Nat) (b : Bool) (T : ResTree)
    (hv : T.valid (restrictCNF v b F)) :
    ∃ T' : ResTree, T'.valid F ∧
      (∀ l ∈ T'.clause, l ∈ T.clause ∨ l = (v, !b)) := by
  induction T with
  | axiom_ C =>
    simp only [ResTree.valid, restrictCNF, List.mem_map, List.mem_filter] at hv
    obtain ⟨C₀, ⟨hC₀_in, _⟩, rfl⟩ := hv
    refine ⟨ResTree.axiom_ C₀, hC₀_in, ?_⟩
    intro l hl
    by_cases hlv : l = (v, !b)
    · exact Or.inr hlv
    · left
      simp only [ResTree.clause, removeLit, List.mem_filter, decide_eq_true_eq]
      exact ⟨hl, hlv⟩
  | resolve u tPos tNeg ihPos ihNeg =>
    obtain ⟨T₁, hv₁, hsub₁⟩ := ihPos hv.1
    obtain ⟨T₂, hv₂, hsub₂⟩ := ihNeg hv.2
    refine ⟨ResTree.resolve u T₁ T₂, ⟨hv₁, hv₂⟩, ?_⟩
    intro l hl
    simp only [ResTree.clause, List.mem_append, removeLit, List.mem_filter, decide_eq_true_eq] at hl ⊢
    rcases hl with ⟨hl₁, hne₁⟩ | ⟨hl₂, hne₂⟩
    · rcases hsub₁ l hl₁ with hmem | heq
      · exact Or.inl (Or.inl ⟨hmem, hne₁⟩)
      · exact Or.inr heq
    · rcases hsub₂ l hl₂ with hmem | heq
      · exact Or.inl (Or.inr ⟨hmem, hne₂⟩)
      · exact Or.inr heq

/-- Combine refutations of `restrictCNF v true F` and `restrictCNF v false F` into a refutation of `F`! -/
private theorem combine_branch_refutations (F : CNF) (v : Nat)
    (T₁ T₂ : ResTree)
    (hv₁ : T₁.valid (restrictCNF v true F)) (he₁ : T₁.clause = [])
    (hv₂ : T₂.valid (restrictCNF v false F)) (he₂ : T₂.clause = []) :
    ∃ T : ResTree, T.valid F ∧ T.clause = [] := by
  obtain ⟨T₁', hv₁', hsub₁⟩ := lift_resolution_restrict F v true T₁ hv₁
  obtain ⟨T₂', hv₂', hsub₂⟩ := lift_resolution_restrict F v false T₂ hv₂
  refine ⟨ResTree.resolve v T₂' T₁', ⟨hv₂', hv₁'⟩, ?_⟩
  simp only [ResTree.clause]
  have hrm₂ : removeLit (v, true) T₂'.clause = [] := by
    unfold removeLit
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    simp only [List.mem_filter, decide_eq_true_eq] at hl
    rcases hsub₂ l hl.1 with hmem | heq
    · rw [he₂] at hmem; simp at hmem
    · exact hl.2 (by simpa using heq)
  have hrm₁ : removeLit (v, false) T₁'.clause = [] := by
    unfold removeLit
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    simp only [List.mem_filter, decide_eq_true_eq] at hl
    rcases hsub₁ l hl.1 with hmem | heq
    · rw [he₁] at hmem; simp at hmem
    · exact hl.2 (by simpa using heq)
  rw [hrm₂, hrm₁]; rfl

/-! ### Part 4: DPLL Algorithm, Soundness & Resolution Extraction -/

/-- Find a unit clause `[l]` in `F` whose variable lies in `vars`. -/
def findUnitIn (vars : List Nat) : CNF → Option Lit
  | [] => none
  | [l] :: rest => if l.1 ∈ vars then some l else findUnitIn vars rest
  | _ :: rest => findUnitIn vars rest

private theorem findUnitIn_spec (vars : List Nat) (F : CNF) (l : Lit)
    (h : findUnitIn vars F = some l) : [l] ∈ F ∧ l.1 ∈ vars := by
  induction F with
  | nil => simp [findUnitIn] at h
  | cons C rest ih =>
    cases C with
    | nil =>
      obtain ⟨hm, hv⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hv⟩
    | cons a t =>
      cases t with
      | nil =>
        simp only [findUnitIn] at h
        by_cases ha : a.1 ∈ vars
        · simp only [ha, ite_true, Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons_self .., ha⟩
        · simp only [ha, ite_false] at h
          obtain ⟨hm, hv⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ hm, hv⟩
      | cons _ _ =>
        obtain ⟨hm, hv⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, hv⟩

/-- All variables occurring in `F` belong to `vars`. -/
def varsSubset (F : CNF) (vars : List Nat) : Prop :=
  ∀ C ∈ F, ∀ l ∈ C, l.1 ∈ vars

private theorem varsSubset_restrict_filter (F : CNF) (v : Nat) (b : Bool) (vars : List Nat)
    (hsub : varsSubset F vars) :
    varsSubset (restrictCNF v b F) (vars.filter (fun u => decide (u ≠ v))) := by
  intro C hC l hl
  simp only [restrictCNF, List.mem_map, List.mem_filter] at hC
  obtain ⟨C₀, ⟨hC₀_in, hC₀_not⟩, rfl⟩ := hC
  simp only [removeLit, List.mem_filter, decide_eq_true_eq] at hl
  have hmem := hsub C₀ hC₀_in l hl.1
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨hmem, ?_⟩
  intro hlv
  cases hlb : l.2
  · cases b
    · have heq : l = (v, false) := Prod.ext hlv hlb
      have hcont : C₀.contains (v, false) = true := List.contains_iff_mem.mpr (heq ▸ hl.1)
      rw [hcont] at hC₀_not; simp at hC₀_not
    · exact hl.2 (Prod.ext hlv (by simp [hlb]))
  · cases b
    · exact hl.2 (Prod.ext hlv (by simp [hlb]))
    · have heq : l = (v, true) := Prod.ext hlv hlb
      have hcont : C₀.contains (v, true) = true := List.contains_iff_mem.mpr (heq ▸ hl.1)
      rw [hcont] at hC₀_not; simp at hC₀_not

private theorem varsSubset_restrict_cons (F : CNF) (v : Nat) (b : Bool) (vars : List Nat)
    (hsub : varsSubset F (v :: vars)) :
    varsSubset (restrictCNF v b F) vars := by
  intro C hC l hl
  have hfilt := varsSubset_restrict_filter F v b (v :: vars) hsub C hC l hl
  simp only [List.mem_filter, List.mem_cons, decide_eq_true_eq] at hfilt
  rcases hfilt.1 with heq | hrest
  · exact absurd heq hfilt.2
  · exact hrest

private theorem length_filter_ne_lt (vars : List Nat) (v : Nat) (hv : v ∈ vars) :
    (vars.filter (fun u => decide (u ≠ v))).length < vars.length := by
  induction vars with
  | nil => simp at hv
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases hav : a = v
    · subst hav
      have hfa : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
      simp only [hfa, Bool.false_eq_true, ite_false]
      have hle := List.length_filter_le (fun u => decide (u ≠ a)) rest
      omega
    · have hfa : decide (a ≠ v) = true := decide_eq_true hav
      simp only [hfa, ite_true, List.length_cons]
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hvr
      · exact absurd rfl hav
      · have := ih hvr; omega

/-- Fuel-indexed DPLL solver with unit propagation and backtracking. -/
def dpllAux : Nat → List Nat → CNF → Option Assign
  | 0, _, F =>
      if F.contains [] then none
      else if F.isEmpty then some (fun _ => false)
      else none
  | fuel + 1, vars, F =>
      if F.contains [] then none
      else if F.isEmpty then some (fun _ => false)
      else
        match findUnitIn vars F with
        | some (v, b) =>
            match dpllAux fuel (vars.filter (fun u => decide (u ≠ v))) (restrictCNF v b F) with
            | some α => some (setVar α v b)
            | none => none
        | none =>
            match vars with
            | [] => none
            | v :: rest =>
                match dpllAux fuel rest (restrictCNF v true F) with
                | some α => some (setVar α v true)
                | none =>
                    match dpllAux fuel rest (restrictCNF v false F) with
                    | some α => some (setVar α v false)
                    | none => none

/-- DPLL decision procedure over variable list `vars`. -/
def dpll (vars : List Nat) (F : CNF) : Option Assign :=
  dpllAux vars.length vars F

private theorem evalCNF_setVar_of_restrict (α : Assign) (v : Nat) (b : Bool) (F : CNF)
    (h : evalCNF α (restrictCNF v b F) = true) :
    evalCNF (setVar α v b) F = true := by
  have hvar : setVar α v b v = b := by simp [setVar]
  rw [← evalCNF_restrict (setVar α v b) v b F hvar]
  rw [evalCNF_iff] at h ⊢
  intro C hC
  have hCsat := h C hC
  rw [evalClause_iff] at hCsat ⊢
  obtain ⟨l, hl, hlit⟩ := hCsat
  refine ⟨l, hl, ?_⟩
  simp only [restrictCNF, List.mem_map, List.mem_filter] at hC
  obtain ⟨C₀, ⟨_, hC₀_not⟩, rfl⟩ := hC
  simp only [removeLit, List.mem_filter, decide_eq_true_eq] at hl
  have hne : l.1 ≠ v := by
    intro hlv
    cases hlb : l.2
    · cases b
      · have heq : l = (v, false) := Prod.ext hlv hlb
        have hcont : C₀.contains (v, false) = true := List.contains_iff_mem.mpr (heq ▸ hl.1)
        rw [hcont] at hC₀_not; simp at hC₀_not
      · exact hl.2 (Prod.ext hlv (by simp [hlb]))
    · cases b
      · exact hl.2 (Prod.ext hlv (by simp [hlb]))
      · have heq : l = (v, true) := Prod.ext hlv hlb
        have hcont : C₀.contains (v, true) = true := List.contains_iff_mem.mpr (heq ▸ hl.1)
        rw [hcont] at hC₀_not; simp at hC₀_not
  cases hlb : l.2 <;> simp [evalLit, setVar, hne, hlb] at hlit ⊢ <;> exact hlit

private theorem dpllAux_sound : ∀ (fuel : Nat) (vars : List Nat) (F : CNF) (α : Assign),
    dpllAux fuel vars F = some α → evalCNF α F = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro vars F α h
    simp only [dpllAux] at h
    split at h
    · simp at h
    · split at h
      · rename_i hemp
        cases F with
        | nil => rfl
        | cons _ _ => simp at hemp
      · simp at h
  | succ fuel ih =>
    intro vars F α h
    simp only [dpllAux] at h
    split at h
    · simp at h
    · split at h
      · rename_i hemp
        cases F with
        | nil => rfl
        | cons _ _ => simp at hemp
      · cases hu : findUnitIn vars F with
        | some l =>
          rw [hu] at h
          rcases l with ⟨v, b⟩
          dsimp only at h
          cases hrec : dpllAux fuel (vars.filter (fun u => decide (u ≠ v))) (restrictCNF v b F) with
          | none => rw [hrec] at h; simp at h
          | some α' =>
            rw [hrec] at h
            simp only [Option.some.injEq] at h
            subst h
            exact evalCNF_setVar_of_restrict α' v b F (ih _ _ α' hrec)
        | none =>
          rw [hu] at h
          dsimp only at h
          cases vars with
          | nil => simp at h
          | cons v rest =>
            dsimp only at h
            cases h1 : dpllAux fuel rest (restrictCNF v true F) with
            | some α' =>
              rw [h1] at h
              simp only [Option.some.injEq] at h
              subst h
              exact evalCNF_setVar_of_restrict α' v true F (ih _ _ α' h1)
            | none =>
              rw [h1] at h
              cases h2 : dpllAux fuel rest (restrictCNF v false F) with
              | none => rw [h2] at h; simp at h
              | some α' =>
                rw [h2] at h
                simp only [Option.some.injEq] at h
                subst h
                exact evalCNF_setVar_of_restrict α' v false F (ih _ _ α' h2)

/-- **Theorem 197b (DPLL Soundness)**:
    Whenever `dpll vars F = some α`, `α` is a satisfying assignment of `F`. -/
theorem dpll_sound (vars : List Nat) (F : CNF) (α : Assign) (h : dpll vars F = some α) :
    evalCNF α F = true :=
  dpllAux_sound vars.length vars F α h

private theorem unit_refutation_lift (F : CNF) (v : Nat) (b : Bool) (hunit : [(v, b)] ∈ F)
    (T : ResTree) (hv : T.valid (restrictCNF v b F)) (he : T.clause = []) :
    ∃ T' : ResTree, T'.valid F ∧ T'.clause = [] := by
  obtain ⟨T₁, hv₁, hsub₁⟩ := lift_resolution_restrict F v b T hv
  have hrm : removeLit (v, !b) T₁.clause = [] := by
    unfold removeLit
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    simp only [List.mem_filter, decide_eq_true_eq] at hl
    rcases hsub₁ l hl.1 with hmem | heq
    · rw [he] at hmem; simp at hmem
    · exact hl.2 heq
  cases b
  · refine ⟨ResTree.resolve v T₁ (ResTree.axiom_ [(v, false)]), ⟨hv₁, hunit⟩, ?_⟩
    simp only [ResTree.clause]
    have hrm' : removeLit (v, true) T₁.clause = [] := by simpa using hrm
    rw [hrm']
    simp [removeLit]
  · refine ⟨ResTree.resolve v (ResTree.axiom_ [(v, true)]) T₁, ⟨hunit, hv₁⟩, ?_⟩
    simp only [ResTree.clause]
    have hrm' : removeLit (v, false) T₁.clause = [] := by simpa using hrm
    rw [hrm']
    simp [removeLit]

private theorem dpllAux_unsat_extracts_resolution :
    ∀ (fuel : Nat) (vars : List Nat) (F : CNF),
      vars.length ≤ fuel → varsSubset F vars → dpllAux fuel vars F = none →
      ∃ T : ResTree, T.valid F ∧ T.clause = [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro vars F hlen hsub hnone
    have hvars : vars = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hvars
    simp only [dpllAux] at hnone
    by_cases hcont : F.contains [] = true
    · exact ⟨ResTree.axiom_ [], List.contains_iff_mem.mp hcont, rfl⟩
    · have hne : F ≠ [] := by
        intro hempty; subst hempty; simp at hnone
      cases F with
      | nil => exact absurd rfl hne
      | cons C rest =>
        cases C with
        | nil => exact ⟨ResTree.axiom_ [], List.mem_cons_self .., rfl⟩
        | cons l _ =>
          have := hsub (l :: _) (List.mem_cons_self ..) l (List.mem_cons_self ..)
          simp at this
  | succ fuel ih =>
    intro vars F hlen hsub hnone
    simp only [dpllAux] at hnone
    by_cases hcont : F.contains [] = true
    · exact ⟨ResTree.axiom_ [], List.contains_iff_mem.mp hcont, rfl⟩
    · simp only [hcont, Bool.false_eq_true, ite_false] at hnone
      by_cases hemp : F.isEmpty = true
      · simp only [hemp, ite_true] at hnone; cases hnone
      · simp only [hemp, Bool.false_eq_true, ite_false] at hnone
        cases hu : findUnitIn vars F with
        | some l =>
          rw [hu] at hnone
          rcases l with ⟨v, b⟩
          dsimp only at hnone
          obtain ⟨hunit_mem, hv_in⟩ := findUnitIn_spec vars F (v, b) hu
          cases hrec : dpllAux fuel (vars.filter (fun u => decide (u ≠ v))) (restrictCNF v b F) with
          | some α => rw [hrec] at hnone; cases hnone
          | none =>
            have hlt := length_filter_ne_lt vars v hv_in
            obtain ⟨T, hvT, heT⟩ := ih (vars.filter (fun u => decide (u ≠ v))) (restrictCNF v b F)
              (by omega) (varsSubset_restrict_filter F v b vars hsub) hrec
            exact unit_refutation_lift F v b hunit_mem T hvT heT
        | none =>
          rw [hu] at hnone
          dsimp only at hnone
          cases vars with
          | nil =>
            cases F with
            | nil => simp at hemp
            | cons C rest =>
              cases C with
              | nil => exact ⟨ResTree.axiom_ [], List.mem_cons_self .., rfl⟩
              | cons l _ =>
                have := hsub (l :: _) (List.mem_cons_self ..) l (List.mem_cons_self ..)
                simp at this
          | cons v rest =>
            dsimp only at hnone
            simp only [List.length_cons] at hlen
            cases h1 : dpllAux fuel rest (restrictCNF v true F) with
            | some α => rw [h1] at hnone; cases hnone
            | none =>
              rw [h1] at hnone
              cases h2 : dpllAux fuel rest (restrictCNF v false F) with
              | some α => rw [h2] at hnone; cases hnone
              | none =>
                obtain ⟨T₁, hv₁, he₁⟩ := ih rest (restrictCNF v true F) (by omega)
                  (varsSubset_restrict_cons F v true rest hsub) h1
                obtain ⟨T₂, hv₂, he₂⟩ := ih rest (restrictCNF v false F) (by omega)
                  (varsSubset_restrict_cons F v false rest hsub) h2
                exact combine_branch_refutations F v T₁ T₂ hv₁ he₁ hv₂ he₂

/-- **Theorem 197c (DPLL UNSAT → Tree-Like Resolution Refutation Extraction)**:
    Whenever all variables of `F` lie in `vars` and `dpll vars F = none`, there exists a
    valid tree-like resolution refutation `T` of `F`. -/
theorem dpll_unsat_extracts_resolution (vars : List Nat) (F : CNF)
    (hsub : varsSubset F vars) (hnone : dpll vars F = none) :
    ∃ T : ResTree, T.valid F ∧ T.clause = [] :=
  dpllAux_unsat_extracts_resolution vars.length vars F (Nat.le_refl _) hsub hnone

/-- **Theorem 197d (DPLL Completeness & Equivalence to Tree-Like Resolution)**:
    For any CNF `F` over variables `vars`, the following are equivalent:
    1. `dpll vars F = none`,
    2. `F` is unsatisfiable (`∀ α, evalCNF α F = false`),
    3. `F` admits a valid tree-like resolution refutation. -/
theorem dpll_complete_iff_sat (vars : List Nat) (F : CNF) (hsub : varsSubset F vars) :
    (dpll vars F = none ↔ ∀ α : Assign, evalCNF α F = false) ∧
    ((∀ α : Assign, evalCNF α F = false) ↔ ∃ T : ResTree, T.valid F ∧ T.clause = []) := by
  constructor
  · constructor
    · intro hnone
      obtain ⟨T, hv, he⟩ := dpll_unsat_extracts_resolution vars F hsub hnone
      exact resTree_refutation_implies_unsat F T hv he
    · intro hunsat
      cases hd : dpll vars F with
      | none => rfl
      | some α =>
        have hsat := dpll_sound vars F α hd
        have hf := hunsat α
        rw [hsat] at hf; cases hf
  · constructor
    · intro hunsat
      have hnone : dpll vars F = none := by
        cases hd : dpll vars F with
        | none => rfl
        | some α =>
          have hsat := dpll_sound vars F α hd
          have hf := hunsat α
          rw [hsat] at hf; cases hf
      exact dpll_unsat_extracts_resolution vars F hsub hnone
    · intro ⟨T, hv, he⟩
      exact resTree_refutation_implies_unsat F T hv he

#print axioms resTree_sound
#print axioms dpll_sound
#print axioms dpll_unsat_extracts_resolution
#print axioms dpll_complete_iff_sat

end ComplexityTheory.DPLLResolution
