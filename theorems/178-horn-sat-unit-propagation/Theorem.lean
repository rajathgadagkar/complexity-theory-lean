/-!
# Theorem 178: Horn-SAT Unit-Propagation Completeness & Minimal Model Characterization

## Formalized Results
1. `hornStep_monotone`: Each forward-chaining round is monotone on Boolean assignments.
2. `hornSolve_le_any_model`: Any satisfying assignment `v` of a Horn formula `φ` dominates
   the forward-chaining assignment `hornSolve φ` pointwise (`hornSolve φ i = true → v i = true`).
3. `hornSolve_all_definite`: After `n` rounds, `hornSolve φ` satisfies every definite clause
   (every clause with a positive head).
4. `horn_sat_iff_minimal_model`: A Horn formula `φ` is satisfiable if and only if
   `hornSolve φ` satisfies `φ` (in which case it is the unique coordinatewise-minimal model).
-/

namespace ComplexityTheory.HornSAT

/-- A Horn clause has at most one positive literal `head : Option (Fin n)` and
    a list of negative literals `body : List (Fin n)` (meaning `⋀_{j ∈ body} x_j → head`). -/
structure HornClause (n : Nat) where
  head : Option (Fin n)
  body : List (Fin n)

/-- A Horn formula is a list of Horn clauses. -/
abbrev HornFormula (n : Nat) := List (HornClause n)

/-- Whether all body variables of a clause are currently true under `v`. -/
def bodyTrue {n : Nat} (v : Fin n → Bool) (body : List (Fin n)) : Bool :=
  body.all v

/-- Whether assignment `v` satisfies a single Horn clause. -/
def evalClause {n : Nat} (v : Fin n → Bool) (c : HornClause n) : Bool :=
  if bodyTrue v c.body then
    match c.head with
    | some h => v h
    | none => false
  else true

/-- Whether assignment `v` satisfies a Horn formula. -/
def evalFormula {n : Nat} (v : Fin n → Bool) (φ : HornFormula n) : Bool :=
  φ.all (evalClause v)

/-- Satisfiability of a Horn formula. -/
def IsSat {n : Nat} (φ : HornFormula n) : Prop :=
  ∃ v : Fin n → Bool, evalFormula v φ = true

/-- One round of forward-chaining (unit propagation): set `i` to `true` if already `true`
    or if some definite clause with head `i` has all its body variables `true`. -/
def hornStep {n : Nat} (φ : HornFormula n) (v : Fin n → Bool) (i : Fin n) : Bool :=
  v i || φ.any (fun c => decide (c.head = some i) && bodyTrue v c.body)

/-- Iterated forward chaining starting from the all-`false` assignment. -/
def hornIter {n : Nat} (φ : HornFormula n) : Nat → (Fin n → Bool)
  | 0 => fun _ => false
  | k + 1 => hornStep φ (hornIter φ k)

/-- The canonical Horn-SAT solver runs `n` rounds of forward chaining. -/
def hornSolve {n : Nat} (φ : HornFormula n) : Fin n → Bool :=
  hornIter φ n

/-- Pointwise order `v ≤ w` on Boolean assignments. -/
def AssignLe {n : Nat} (v w : Fin n → Bool) : Prop :=
  ∀ i : Fin n, v i = true → w i = true

/-- Count of variables assigned `true`. -/
def countTrue {n : Nat} (v : Fin n → Bool) : Nat :=
  (List.finRange n).countP v

theorem bodyTrue_mono {n : Nat} {v w : Fin n → Bool} (hle : AssignLe v w)
    (body : List (Fin n)) (hb : bodyTrue v body = true) : bodyTrue w body = true := by
  simp only [bodyTrue, List.all_eq_true] at hb ⊢
  intro i hi
  exact hle i (hb i hi)

/-- **Theorem 178a (Monotonicity of Forward Chaining)**: `v ≤ hornStep φ v`. -/
theorem hornStep_monotone {n : Nat} (φ : HornFormula n) (v : Fin n → Bool) :
    AssignLe v (hornStep φ v) := by
  intro i hi
  simp [hornStep, hi]

theorem hornIter_le_succ {n : Nat} (φ : HornFormula n) (k : Nat) :
    AssignLe (hornIter φ k) (hornIter φ (k + 1)) :=
  hornStep_monotone φ (hornIter φ k)

/-- Any satisfying model `v` of `φ` is closed under `hornStep`. -/
theorem hornStep_le_model {n : Nat} {φ : HornFormula n} {u v : Fin n → Bool}
    (hmodel : evalFormula v φ = true) (hle : AssignLe u v) :
    AssignLe (hornStep φ u) v := by
  intro i hi
  simp only [hornStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hi
  rcases hi with hui | ⟨c, hc, hhead, hbody⟩
  · exact hle i hui
  · simp only [evalFormula, List.all_eq_true] at hmodel
    have hsat := hmodel c hc
    have hbv : bodyTrue v c.body = true := bodyTrue_mono hle c.body hbody
    simp only [evalClause, hbv, ite_true, hhead] at hsat
    exact hsat

/-- **Theorem 178b (Minimal Model Dominance)**: Every satisfying assignment `v` of `φ`
    dominates `hornSolve φ` pointwise. -/
theorem hornSolve_le_any_model {n : Nat} {φ : HornFormula n} {v : Fin n → Bool}
    (hmodel : evalFormula v φ = true) : AssignLe (hornSolve φ) v := by
  suffices h : ∀ k, AssignLe (hornIter φ k) v from h n
  intro k
  induction k with
  | zero => intro i hi; simp [hornIter] at hi
  | succ k ih => exact hornStep_le_model hmodel ih

theorem countTrue_le {n : Nat} (v : Fin n → Bool) : countTrue v ≤ n := by
  have h1 : (List.finRange n).countP v ≤ (List.finRange n).length := List.countP_le_length
  simpa [countTrue, List.length_finRange] using h1

theorem countP_lt_of_strict {α : Type} (l : List α) (p q : α → Bool)
    (hle : ∀ x ∈ l, p x = true → q x = true)
    (hstrict : ∃ x ∈ l, p x = false ∧ q x = true) :
    l.countP p < l.countP q := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hstrict; simp at hm
  | cons a t ih =>
    obtain ⟨x, hx, hpx, hqx⟩ := hstrict
    simp only [List.mem_cons] at hx
    have hle_t : ∀ y ∈ t, p y = true → q y = true := fun y hy => hle y (List.mem_cons_of_mem a hy)
    have hcount_le : ∀ (m : List α), (∀ y ∈ m, p y = true → q y = true) → m.countP p ≤ m.countP q := by
      intro m hm
      induction m with
      | nil => simp
      | cons b rest ihr =>
        have h1 := ihr (fun y hy => hm y (List.mem_cons_of_mem b hy))
        simp only [List.countP_cons]
        cases hpb : p b
        · cases q b <;> simp <;> omega
        · have hqb := hm b (List.mem_cons_self ..) hpb
          rw [hqb]; simp; omega
    rcases hx with rfl | hxt
    · simp only [List.countP_cons, hpx, hqx]
      have := hcount_le t hle_t
      simp; omega
    · have ih_t := ih hle_t ⟨x, hxt, hpx, hqx⟩
      simp only [List.countP_cons]
      cases hpa : p a
      · cases q a <;> simp <;> omega
      · have hqa := hle a (List.mem_cons_self ..) hpa
        rw [hqa]; simp; omega

theorem hornIter_fixed_of_eq {n : Nat} (φ : HornFormula n) {k : Nat}
    (heq : hornIter φ (k + 1) = hornIter φ k) :
    ∀ m ≥ k, hornIter φ m = hornIter φ k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    show hornStep φ (hornIter φ (k + d)) = hornIter φ k
    rw [ih (Nat.le_add_right k d)]
    exact heq

/-- Within `n` rounds, `hornIter φ` must reach a fixed point (`hornStep φ (hornSolve φ) = hornSolve φ`). -/
theorem hornSolve_fixed_point {n : Nat} (φ : HornFormula n) :
    hornStep φ (hornSolve φ) = hornSolve φ := by
  -- Either some step `k < n` is already a fixed point, or `countTrue (hornIter φ k) ≥ k` for all `k ≤ n`.
  suffices h : (∃ k ≤ n, hornIter φ (k + 1) = hornIter φ k) ∨ countTrue (hornIter φ n) ≥ n by
    rcases h with ⟨k, hkn, heq⟩ | hfull
    · have h1 := hornIter_fixed_of_eq φ heq n hkn
      have h2 := hornIter_fixed_of_eq φ heq (n + 1) (by omega)
      show hornIter φ (n + 1) = hornIter φ n
      rw [h1, h2]
    · funext i
      cases hi : hornSolve φ i
      · -- If `hornSolve φ i = false`, then `countTrue (hornSolve φ) < n`, contradicting `hfull`!
        exfalso
        have hlt : countTrue (hornSolve φ) < countTrue (fun _ : Fin n => true) :=
          countP_lt_of_strict (List.finRange n) (hornSolve φ) (fun _ => true)
            (fun _ _ _ => rfl) ⟨i, List.mem_finRange i, hi, rfl⟩
        have hall : countTrue (fun _ : Fin n => true) = n := by
          simp [countTrue, List.length_finRange]
        rw [hall] at hlt
        exact Nat.not_lt.mpr hfull hlt
      · simp [hornStep, hi]
  -- Prove by induction on `m ≤ n` that either there is a fixed point `k < m` or `countTrue (hornIter φ m) ≥ m`.
  suffices hind : ∀ m, (∃ k < m, hornIter φ (k + 1) = hornIter φ k) ∨ countTrue (hornIter φ m) ≥ m by
    rcases hind n with ⟨k, hkn, heq⟩ | hfull
    · left; exact ⟨k, Nat.le_of_lt hkn, heq⟩
    · right; exact hfull
  intro m
  induction m with
  | zero => right; exact Nat.zero_le _
  | succ m ih =>
    rcases ih with ⟨k, hkm, heq⟩ | hcnt
    · left; exact ⟨k, Nat.lt_succ_of_lt hkm, heq⟩
    · by_cases hsame : ∃ i : Fin n, hornIter φ m i = false ∧ hornIter φ (m + 1) i = true
      · right
        obtain ⟨i, h0, h1⟩ := hsame
        have hlt : countTrue (hornIter φ m) < countTrue (hornIter φ (m + 1)) :=
          countP_lt_of_strict (List.finRange n) (hornIter φ m) (hornIter φ (m + 1))
            (fun x _ => hornIter_le_succ φ m x) ⟨i, List.mem_finRange i, h0, h1⟩
        omega
      · left
        refine ⟨m, Nat.lt_succ_self m, ?_⟩
        funext i
        cases hm : hornIter φ m i
        · cases hm1 : hornIter φ (m + 1) i
          · rfl
          · exfalso; exact hsame ⟨i, hm, hm1⟩
        · exact hornIter_le_succ φ m i hm

/-- **Theorem 178c (Definite-Clause Satisfaction)**: `hornSolve φ` satisfies every definite clause of `φ`. -/
theorem hornSolve_all_definite {n : Nat} (φ : HornFormula n) (c : HornClause n) (hc : c ∈ φ)
    (i : Fin n) (hhead : c.head = some i) : evalClause (hornSolve φ) c = true := by
  simp only [evalClause, hhead]
  cases hb : bodyTrue (hornSolve φ) c.body
  · simp
  · simp only [ite_true]
    have hfix := congrFun (hornSolve_fixed_point φ) i
    rw [← hfix]
    simp only [hornStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    exact ⟨c, hc, hhead, hb⟩

/-- **Theorem 178d (Horn-SAT Soundness, Completeness & Unique Minimal Model)**:
    A Horn formula `φ` is satisfiable iff `hornSolve φ` satisfies `φ`. -/
theorem horn_sat_iff_minimal_model {n : Nat} (φ : HornFormula n) :
    IsSat φ ↔ evalFormula (hornSolve φ) φ = true := by
  constructor
  · rintro ⟨v, hv⟩
    have hle : AssignLe (hornSolve φ) v := hornSolve_le_any_model hv
    simp only [evalFormula, List.all_eq_true] at hv ⊢
    intro c hc
    cases hhead : c.head with
    | some i => exact hornSolve_all_definite φ c hc i hhead
    | none =>
      simp only [evalClause, hhead]
      cases hb : bodyTrue (hornSolve φ) c.body
      · simp
      · exfalso
        have hbv : bodyTrue v c.body = true := bodyTrue_mono hle c.body hb
        have hvc := hv c hc
        simp [evalClause, hhead, hbv] at hvc
  · intro h
    exact ⟨hornSolve φ, h⟩

#print axioms hornStep_monotone
#print axioms hornSolve_le_any_model
#print axioms hornSolve_all_definite
#print axioms horn_sat_iff_minimal_model

end ComplexityTheory.HornSAT
