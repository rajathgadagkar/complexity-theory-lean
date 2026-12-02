/-!
# Theorem 2: Implication Graph Characterization of 2-SAT

This file formalizes the complete implication-graph characterization of 2-CNF
satisfiability (Aspvall–Plass–Tarjan 1979):
1. Contrapositive symmetry of reachability: `ℓ ⇝ m → ¬m ⇝ ¬ℓ`.
2. Unsatisfiability criterion: if some variable `xᵢ` has both `xᵢ ⇝ ¬xᵢ` and
   `¬xᵢ ⇝ xᵢ`, then `φ` is unsatisfiable.
3. Satisfiability converse (via the iterative greedy closure algorithm):
   if no variable `xᵢ` has both `xᵢ ⇝ ¬xᵢ` and `¬xᵢ ⇝ xᵢ`, then `φ` is satisfiable.
4. Full iff characterization: `Satisfiable φ ↔ ∀ i, ¬(pos i ⇝ neg i ∧ neg i ⇝ pos i)`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.TwoSAT

/-- A literal over `n` Boolean variables `Fin n`.
    `pol = true` represents `xᵢ`, and `pol = false` represents `¬xᵢ`. -/
structure Lit (n : Nat) where
  var : Fin n
  pol : Bool
deriving DecidableEq, Repr

/-- Logical negation of a literal (`¬¬ℓ = ℓ`). -/
def Lit.neg {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.pol⟩

@[simp] theorem Lit.neg_neg {n : Nat} (l : Lit n) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

theorem Lit.neg_inj {n : Nat} {l₁ l₂ : Lit n} (h : l₁.neg = l₂.neg) : l₁ = l₂ := by
  have := congrArg Lit.neg h
  simpa using this

/-- Positive and negative literal constructors for variable `i`. -/
def Lit.pos {n : Nat} (i : Fin n) : Lit n := ⟨i, true⟩
def Lit.nlit {n : Nat} (i : Fin n) : Lit n := ⟨i, false⟩

/-- Evaluate a literal under a total Boolean assignment `α : Fin n → Bool`. -/
def Lit.eval {n : Nat} (α : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pol then α l.var else !(α l.var)

@[simp] theorem Lit.eval_neg {n : Nat} (α : Fin n → Bool) (l : Lit n) :
    l.neg.eval α = !(l.eval α) := by
  cases l with
  | mk v p => cases p <;> cases hv : α v <;> simp [Lit.neg, Lit.eval, hv]

/-- A 2-CNF clause `(ℓ₁ ∨ ℓ₂)` and a 2-CNF formula (conjunction of clauses). -/
abbrev Clause (n : Nat) := Lit n × Lit n
abbrev Formula (n : Nat) := List (Clause n)

/-- Assignment `α` satisfies `φ` if every clause has at least one true literal. -/
def Satisfies {n : Nat} (α : Fin n → Bool) (φ : Formula n) : Prop :=
  ∀ c ∈ φ, c.1.eval α = true ∨ c.2.eval α = true

/-- A 2-CNF formula is satisfiable if some assignment satisfies it. -/
def Satisfiable {n : Nat} (φ : Formula n) : Prop :=
  ∃ α : Fin n → Bool, Satisfies α φ

/-- Directed edges of the implication graph `G_φ`:
    each clause `(ℓ ∨ m)` contributes `¬ℓ → m` and `¬m → ℓ`. -/
def Edge {n : Nat} (φ : Formula n) (u v : Lit n) : Prop :=
  (u.neg, v) ∈ φ ∨ (v, u.neg) ∈ φ

/-- Contrapositive symmetry of edges: `u → v` implies `¬v → ¬u`. -/
theorem edge_contrapositive {n : Nat} {φ : Formula n} {u v : Lit n}
    (h : Edge φ u v) : Edge φ v.neg u.neg := by
  unfold Edge at h ⊢
  simp only [Lit.neg_neg]
  exact h.symm

/-- Directed reachability `u ⇝ v` in `G_φ` (reflexive-transitive closure of `Edge`). -/
inductive Reach {n : Nat} (φ : Formula n) : Lit n → Lit n → Prop where
  | refl (u : Lit n) : Reach φ u u
  | step {u v w : Lit n} : Edge φ u v → Reach φ v w → Reach φ u w

theorem Reach.single {n : Nat} {φ : Formula n} {u v : Lit n}
    (h : Edge φ u v) : Reach φ u v :=
  Reach.step h (Reach.refl v)

theorem Reach.trans {n : Nat} {φ : Formula n} {u v w : Lit n}
    (h₁ : Reach φ u v) (h₂ : Reach φ v w) : Reach φ u w := by
  induction h₁ with
  | refl _ => exact h₂
  | step he _ ih => exact Reach.step he (ih h₂)

/-- Part (a): Contrapositive symmetry of reachability (`ℓ ⇝ m → ¬m ⇝ ¬ℓ`). -/
theorem reach_contrapositive {n : Nat} {φ : Formula n} {u v : Lit n}
    (h : Reach φ u v) : Reach φ v.neg u.neg := by
  induction h with
  | refl u => exact Reach.refl u.neg
  | step he _ ih => exact ih.trans (Reach.single (edge_contrapositive he))

/-- Soundness of a single implication edge under any satisfying assignment. -/
theorem edge_sound {n : Nat} {φ : Formula n} {α : Fin n → Bool}
    (hsat : Satisfies α φ) {u v : Lit n} (he : Edge φ u v) (hu : u.eval α = true) :
    v.eval α = true := by
  cases he with
  | inl hmem =>
    have hc := hsat (u.neg, v) hmem
    simp only [Lit.eval_neg, hu] at hc
    cases hc with
    | inl hfalse => cases hfalse
    | inr hv => exact hv
  | inr hmem =>
    have hc := hsat (v, u.neg) hmem
    simp only [Lit.eval_neg, hu] at hc
    cases hc with
    | inl hv => exact hv
    | inr hfalse => cases hfalse

/-- Soundness of reachability: if `α` satisfies `φ`, `u ⇝ v`, and `u` is true, then `v` is true. -/
theorem reach_sound {n : Nat} {φ : Formula n} {α : Fin n → Bool}
    (hsat : Satisfies α φ) {u v : Lit n} (hr : Reach φ u v) (hu : u.eval α = true) :
    v.eval α = true := by
  induction hr with
  | refl _ => exact hu
  | step he _ ih => exact ih (edge_sound hsat he hu)

/-- Part (b): If `xᵢ ⇝ ¬xᵢ` and `¬xᵢ ⇝ xᵢ` for some `i`, then `φ` is unsatisfiable. -/
theorem cycle_implies_unsat {n : Nat} {φ : Formula n}
    (h : ∃ i : Fin n, Reach φ (Lit.pos i) (Lit.nlit i) ∧ Reach φ (Lit.nlit i) (Lit.pos i)) :
    ¬ Satisfiable φ := by
  rintro ⟨α, hsat⟩
  obtain ⟨i, hpn, hnp⟩ := h
  cases hval : α i
  · have h1 : (Lit.nlit i).eval α = true := by simp [Lit.nlit, Lit.eval, hval]
    have h2 : (Lit.pos i).eval α = true := reach_sound hsat hnp h1
    simp [Lit.pos, Lit.eval, hval] at h2
  · have h1 : (Lit.pos i).eval α = true := by simp [Lit.pos, Lit.eval, hval]
    have h2 : (Lit.nlit i).eval α = true := reach_sound hsat hpn h1
    simp [Lit.nlit, Lit.eval, hval] at h2

/-! ### Part (c): Converse via Iterative Greedy Closure -/

/-- Partial evaluation of a literal under a partial assignment `P : Fin n → Option Bool`. -/
def Lit.peval {n : Nat} (P : Fin n → Option Bool) (l : Lit n) : Option Bool :=
  (P l.var).map (fun b => if l.pol then b else !b)

theorem Lit.peval_eq_some_true {n : Nat} (P : Fin n → Option Bool) (l : Lit n) :
    l.peval P = some true ↔ P l.var = some l.pol := by
  cases l with
  | mk v p =>
    cases hv : P v with
    | none => simp [Lit.peval, hv]
    | some b => cases p <;> cases b <;> simp [Lit.peval, hv]

theorem Lit.peval_neg_true {n : Nat} (P : Fin n → Option Bool) (l : Lit n) :
    l.neg.peval P = some true ↔ P l.var = some (!l.pol) := by
  simpa [Lit.neg] using Lit.peval_eq_some_true P l.neg

/-- Closure invariant for a partial assignment `P`:
    every literal reachable from a true literal is also assigned true. -/
def Closed {n : Nat} (φ : Formula n) (P : Fin n → Option Bool) : Prop :=
  ∀ u v : Lit n, u.peval P = some true → Reach φ u v → v.peval P = some true

/-- Number of unassigned variables in `P` among `{0, ..., k - 1}`. -/
def countNoneAux {n : Nat} (P : Fin n → Option Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk =>
    (if (P ⟨k, hk⟩).isNone then 1 else 0) + countNoneAux P k (Nat.le_of_succ_le hk)

def countNone {n : Nat} (P : Fin n → Option Bool) : Nat :=
  countNoneAux P n (Nat.le_refl n)

theorem countNoneAux_eq_zero_iff {n : Nat} (P : Fin n → Option Bool) (k : Nat) (hk : k ≤ n) :
    countNoneAux P k hk = 0 ↔ ∀ (i : Fin n), i.val < k → (P i).isSome := by
  induction k with
  | zero =>
    simp [countNoneAux]
  | succ k ih =>
    simp only [countNoneAux, Nat.add_eq_zero_iff]
    constructor
    · rintro ⟨hhead, htail⟩ i hi
      by_cases heq : i.val = k
      · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
        rw [hfin]
        cases hpk : P ⟨k, hk⟩ with
        | none => simp [hpk] at hhead
        | some b => rfl
      · exact (ih (Nat.le_of_succ_le hk)).mp htail i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)
    · intro hall
      constructor
      · have hsome := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        cases hpk : P ⟨k, hk⟩ with
        | none => simp [hpk] at hsome
        | some b => simp
      · exact (ih (Nat.le_of_succ_le hk)).mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))

theorem exists_none_of_countNone_pos {n : Nat} (P : Fin n → Option Bool)
    (hpos : 0 < countNone P) : ∃ i : Fin n, P i = none := by
  apply Classical.byContradiction
  intro hall
  have hsome : ∀ i : Fin n, (P i).isSome := by
    intro i
    cases hpi : P i with
    | none => exact False.elim (hall ⟨i, hpi⟩)
    | some b => rfl
  have hzero : countNone P = 0 :=
    (countNoneAux_eq_zero_iff P n (Nat.le_refl n)).mpr (fun i _ => hsome i)
  omega

theorem countNoneAux_lt_of_assign {n : Nat} (P P' : Fin n → Option Bool)
    (hmono : ∀ i, (P i).isSome → (P' i).isSome)
    (x : Fin n) (hx : P x = none) (hx' : (P' x).isSome)
    (k : Nat) (hk : k ≤ n) :
    countNoneAux P' k hk ≤ countNoneAux P k hk ∧
    (x.val < k → countNoneAux P' k hk < countNoneAux P k hk) := by
  induction k with
  | zero =>
    simp [countNoneAux]
  | succ k ih =>
    have hrec := ih (Nat.le_of_succ_le hk)
    have hstep : (if (P' ⟨k, hk⟩).isNone then 1 else 0) ≤ (if (P ⟨k, hk⟩).isNone then 1 else 0) := by
      cases hp : P ⟨k, hk⟩ with
      | none =>
        cases hp' : P' ⟨k, hk⟩ <;> simp
      | some b =>
        have hs : (P ⟨k, hk⟩).isSome := by simp [hp]
        have hs' := hmono ⟨k, hk⟩ hs
        cases hp' : P' ⟨k, hk⟩ with
        | none => simp [hp'] at hs'
        | some b' => simp
    constructor
    · simp only [countNoneAux]
      omega
    · intro hxk
      simp only [countNoneAux]
      by_cases heq : x.val = k
      · have hfin : x = ⟨k, hk⟩ := Fin.ext heq
        rw [← hfin]
        cases hp' : P' x with
        | none => simp [hp'] at hx'
        | some b' =>
          simp only [hx, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true]
          omega
      · have hlt : x.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hxk) heq
        have hrec_lt := hrec.2 hlt
        omega

/-- One greedy step: given a closed partial assignment `P` with an unassigned variable `x`,
    choose `ℓ ∈ {x, ¬x}` with `¬(ℓ ⇝ ¬ℓ)`, assign `ℓ` and all literals reachable from `ℓ`
    to true, and their negations to false. -/
noncomputable def extendPartial {n : Nat} (φ : Formula n) (P : Fin n → Option Bool)
    (ℓ : Lit n) : Fin n → Option Bool :=
  open Classical in
  fun y =>
    match P y with
    | some b => some b
    | none =>
      if Reach φ ℓ (Lit.pos y) then
        some true
      else if Reach φ ℓ (Lit.nlit y) then
        some false
      else
        none

theorem extendPartial_spec {n : Nat} {φ : Formula n} {P : Fin n → Option Bool}
    (hclosed : Closed φ P) {ℓ : Lit n}
    (hunassigned : P ℓ.var = none) (hnoloop : ¬ Reach φ ℓ ℓ.neg) :
    let P' := extendPartial φ P ℓ
    (∀ i, (P i).isSome → (P' i).isSome) ∧
    (P' ℓ.var).isSome ∧
    Closed φ P' := by
  open Classical in
  intro P'
  -- Helper 1: ℓ cannot reach both m and ¬m.
  have hno_both : ∀ m : Lit n, ¬ (Reach φ ℓ m ∧ Reach φ ℓ m.neg) := by
    rintro m ⟨h1, h2⟩
    have h3 : Reach φ m.neg.neg ℓ.neg := reach_contrapositive h2
    simp only [Lit.neg_neg] at h3
    exact hnoloop (h1.trans h3)
  -- Helper 2: ℓ cannot reach a literal whose negation is already true under P.
  have hno_conflict : ∀ m : Lit n, Reach φ ℓ m → m.neg.peval P ≠ some true := by
    intro m hrm hmneg
    have hcontra : Reach φ m.neg ℓ.neg := reach_contrapositive hrm
    have hℓneg : ℓ.neg.peval P = some true := hclosed m.neg ℓ.neg hmneg hcontra
    have hpx : P ℓ.var = some (!ℓ.pol) := (Lit.peval_neg_true P ℓ).mp hℓneg
    rw [hunassigned] at hpx
    cases hpx
  -- Characterize `m.peval P' = some true`
  have hpeval : ∀ m : Lit n, m.peval P' = some true ↔ m.peval P = some true ∨ Reach φ ℓ m := by
    intro m
    rw [Lit.peval_eq_some_true, Lit.peval_eq_some_true]
    constructor
    · intro hm'
      dsimp only [P', extendPartial] at hm'
      cases hpm : P m.var with
      | some b =>
        simp only [hpm] at hm'
        exact Or.inl hm'
      | none =>
        simp only [hpm] at hm'
        by_cases hpos : Reach φ ℓ (Lit.pos m.var)
        · simp only [hpos, ↓reduceIte] at hm'
          have hpol : true = m.pol := Option.some.inj hm'
          cases m with
          | mk v p =>
            simp only at hpol
            subst hpol
            exact Or.inr hpos
        · simp only [hpos, ↓reduceIte] at hm'
          by_cases hneg : Reach φ ℓ (Lit.nlit m.var)
          · simp only [hneg, ↓reduceIte] at hm'
            have hpol : false = m.pol := Option.some.inj hm'
            cases m with
            | mk v p =>
              simp only at hpol
              subst hpol
              exact Or.inr hneg
          · simp only [hneg, ↓reduceIte] at hm'
            cases hm'
    · intro hor
      dsimp only [P', extendPartial]
      cases hor with
      | inl hpm =>
        simp [hpm]
      | inr hrm =>
        cases hpm : P m.var with
        | some b =>
          by_cases hbeq : b = m.pol
          · simp [hbeq]
          · exfalso
            have hbeqn : b = !m.pol := by
              cases b <;> cases mp : m.pol <;> simp_all
            have hmneg : m.neg.peval P = some true :=
              (Lit.peval_neg_true P m).mpr (by rw [hpm, hbeqn])
            exact hno_conflict m hrm hmneg
        | none =>
          cases m with
          | mk v p =>
            cases p with
            | true =>
              have hpos : Reach φ ℓ (Lit.pos v) := hrm
              simp [hpos]
            | false =>
              have hneg : Reach φ ℓ (Lit.nlit v) := hrm
              have hnpos : ¬ Reach φ ℓ (Lit.pos v) := fun hp =>
                hno_both (Lit.pos v) ⟨hp, hneg⟩
              simp [hnpos, hneg]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    dsimp only [P', extendPartial]
    cases hpi : P i with
    | none => simp [hpi] at hi
    | some b => rfl
  · have hℓ' : ℓ.peval P' = some true := (hpeval ℓ).mpr (Or.inr (Reach.refl ℓ))
    have hpx' : P' ℓ.var = some ℓ.pol := (Lit.peval_eq_some_true P' ℓ).mp hℓ'
    simp [hpx']
  · intro u v hu huv
    rw [hpeval] at hu ⊢
    cases hu with
    | inl hup => exact Or.inl (hclosed u v hup huv)
    | inr hℓu => exact Or.inr (hℓu.trans huv)

/-- Strong induction producing a total closed assignment from any closed partial assignment. -/
theorem complete_closed_aux {n : Nat} {φ : Formula n}
    (hno : ∀ i : Fin n, ¬ (Reach φ (Lit.pos i) (Lit.nlit i) ∧ Reach φ (Lit.nlit i) (Lit.pos i))) :
    ∀ k : Nat, ∀ P : Fin n → Option Bool, countNone P = k → Closed φ P →
    ∃ P_tot : Fin n → Option Bool, (∀ i, (P_tot i).isSome) ∧ Closed φ P_tot := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro P hcnt hclosed
    cases k with
    | zero =>
      refine ⟨P, ?_, hclosed⟩
      intro i
      exact (countNoneAux_eq_zero_iff P n (Nat.le_refl n)).mp hcnt i i.isLt
    | succ k' =>
      have hpos : 0 < countNone P := by omega
      obtain ⟨x, hx⟩ := exists_none_of_countNone_pos P hpos
      have hℓ_exists : ∃ ℓ : Lit n, ℓ.var = x ∧ ¬ Reach φ ℓ ℓ.neg := by
        by_cases hpn : Reach φ (Lit.pos x) (Lit.nlit x)
        · refine ⟨Lit.nlit x, rfl, ?_⟩
          intro hnp
          exact hno x ⟨hpn, hnp⟩
        · exact ⟨Lit.pos x, rfl, hpn⟩
      obtain ⟨ℓ, hℓvar, hnoloop⟩ := hℓ_exists
      have hun : P ℓ.var = none := by rw [hℓvar]; exact hx
      obtain ⟨hmono, hℓsome, hclosed'⟩ := extendPartial_spec hclosed hun hnoloop
      let P' := extendPartial φ P ℓ
      have hxsome : (P' x).isSome := by rw [← hℓvar]; exact hℓsome
      have hlt : countNone P' < countNone P :=
        (countNoneAux_lt_of_assign P P' hmono x hx hxsome n (Nat.le_refl n)).2 x.isLt
      rw [hcnt] at hlt
      exact ih (countNone P') hlt P' rfl hclosed'

/-- Part (c): If no variable has both `xᵢ ⇝ ¬xᵢ` and `¬xᵢ ⇝ xᵢ`, then `φ` is satisfiable. -/
theorem no_cycle_implies_sat {n : Nat} {φ : Formula n}
    (hno : ∀ i : Fin n, ¬ (Reach φ (Lit.pos i) (Lit.nlit i) ∧ Reach φ (Lit.nlit i) (Lit.pos i))) :
    Satisfiable φ := by
  let P₀ : Fin n → Option Bool := fun _ => none
  have hclosed₀ : Closed φ P₀ := by
    intro u _ hu
    simp [P₀, Lit.peval] at hu
  obtain ⟨P, htot, hclosed⟩ := complete_closed_aux hno (countNone P₀) P₀ rfl hclosed₀
  let α : Fin n → Bool := fun i => (P i).getD false
  have hpeval_eq : ∀ l : Lit n, l.peval P = some (l.eval α) := by
    intro l
    cases hpi : P l.var with
    | none =>
      have hs := htot l.var
      simp [hpi] at hs
    | some b =>
      cases l with
      | mk v p =>
        simp only [Lit.peval, Lit.eval, α, hpi, Option.map_some, Option.getD_some]
  refine ⟨α, fun c hc => ?_⟩
  cases h1 : c.1.eval α with
  | true => exact Or.inl rfl
  | false =>
    right
    have hneg1 : c.1.neg.peval P = some true := by
      rw [hpeval_eq, Lit.eval_neg, h1]
      rfl
    have hedge : Edge φ c.1.neg c.2 := Or.inl (by simpa using hc)
    have h2p : c.2.peval P = some true := hclosed c.1.neg c.2 hneg1 (Reach.single hedge)
    rw [hpeval_eq] at h2p
    exact Option.some.inj h2p

/-- Main Theorem: 2-SAT Implication Graph Characterization. -/
theorem two_sat_iff_no_contradictory_cycle {n : Nat} (φ : Formula n) :
    Satisfiable φ ↔
      ∀ i : Fin n, ¬ (Reach φ (Lit.pos i) (Lit.nlit i) ∧ Reach φ (Lit.nlit i) (Lit.pos i)) := by
  constructor
  · intro hsat i hcyc
    exact cycle_implies_unsat ⟨i, hcyc⟩ hsat
  · exact no_cycle_implies_sat

#print axioms reach_contrapositive
#print axioms cycle_implies_unsat
#print axioms no_cycle_implies_sat
#print axioms two_sat_iff_no_contradictory_cycle

end ComplexityTheory.TwoSAT
