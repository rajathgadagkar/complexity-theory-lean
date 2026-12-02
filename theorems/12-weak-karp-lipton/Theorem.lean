/-!
# Theorem 12: Weak Karp–Lipton Theorem (Decision-to-Search Self-Reduction for SAT)

This file formalizes the Weak Karp–Lipton Theorem (Karp–Lipton 1980,
Arora–Barak §6.2) and its lexicographic-minimality strengthening:
1. Propositional Boolean formulas `Formula n` over `Fin n` with constants `0, 1`,
   `¬`, `∧`, `∨`, evaluation `Formula.eval`, and variable substitution `Formula.subst`.
2. Substitution lemma (`eval_subst`):
   `(φ.subst i b).eval α = φ.eval (update α i b)`.
3. Explicit decision-to-search self-reduction `findAssignment decideSAT φ`:
   uses a decision oracle `decideSAT : Formula n → Bool` (modeling a polynomial-size
   circuit family `C_n` for `SAT`) for exactly `n` adaptive queries to produce a
   full assignment `Fin n → Bool`.
4. **Weak Karp–Lipton Correctness (`weak_karp_lipton_correct`)**:
   If `decideSAT` decides satisfiability (`decideSAT ψ = true ↔ Satisfiable ψ`),
   then for every satisfiable `φ`, `findAssignment decideSAT φ` satisfies `φ`.
5. **Lexicographic Minimality (`weak_karp_lipton_lex_min`)**:
   `findAssignment decideSAT φ` outputs the **lexicographically smallest**
   satisfying assignment of `φ` (`false < true` on the first differing coordinate).

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.WeakKarpLipton

/-- A propositional Boolean formula over `n` variables `Fin n` with constants `0, 1`. -/
inductive Formula (n : Nat) where
  | const (b : Bool) : Formula n
  | var (i : Fin n) : Formula n
  | not (φ : Formula n) : Formula n
  | and (φ ψ : Formula n) : Formula n
  | or (φ ψ : Formula n) : Formula n
deriving DecidableEq, Repr

/-- Evaluate `φ` under assignment `α : Fin n → Bool`. -/
def Formula.eval {n : Nat} (α : Fin n → Bool) : Formula n → Bool
  | .const b => b
  | .var i => α i
  | .not φ => !(φ.eval α)
  | .and φ ψ => φ.eval α && ψ.eval α
  | .or φ ψ => φ.eval α || ψ.eval α

/-- Substitute constant `b` for variable `i` in `φ` (`φ[xᵢ := b]`). -/
def Formula.subst {n : Nat} (i : Fin n) (b : Bool) : Formula n → Formula n
  | .const c => .const c
  | .var j => if j = i then .const b else .var j
  | .not φ => .not (φ.subst i b)
  | .and φ ψ => .and (φ.subst i b) (ψ.subst i b)
  | .or φ ψ => .or (φ.subst i b) (ψ.subst i b)

/-- Update assignment `α` at coordinate `i` to value `b`. -/
def update {n : Nat} (α : Fin n → Bool) (i : Fin n) (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else α j

/-- Substitution Lemma: evaluating `φ[xᵢ := b]` under `α` equals evaluating `φ`
    under `update α i b`. -/
theorem Formula.eval_subst {n : Nat} (α : Fin n → Bool) (i : Fin n) (b : Bool) (φ : Formula n) :
    (φ.subst i b).eval α = φ.eval (update α i b) := by
  induction φ with
  | const c => rfl
  | var j =>
    simp only [Formula.subst, Formula.eval, update]
    by_cases h : j = i <;> simp [h, Formula.eval]
  | not φ ih =>
    simp [Formula.subst, Formula.eval, ih]
  | and φ ψ ih₁ ih₂ =>
    simp [Formula.subst, Formula.eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    simp [Formula.subst, Formula.eval, ih₁, ih₂]

/-- A formula is satisfiable if some assignment evaluates it to `true`. -/
def Satisfiable {n : Nat} (φ : Formula n) : Prop :=
  ∃ α : Fin n → Bool, φ.eval α = true

/-- A decision oracle (e.g., a `P/poly` circuit `C_n`) decides `SAT` on `Formula n`. -/
def IsSATDecider {n : Nat} (decideSAT : Formula n → Bool) : Prop :=
  ∀ ψ : Formula n, decideSAT ψ = true ↔ Satisfiable ψ

/-- Key Self-Reduction Step: if `φ` is satisfiable, then either `φ[xᵢ := false]`
    is satisfiable, or `φ[xᵢ := true]` is satisfiable. -/
theorem satisfiable_subst_dichotomy {n : Nat} {φ : Formula n} (hsat : Satisfiable φ) (i : Fin n) :
    Satisfiable (φ.subst i false) ∨ Satisfiable (φ.subst i true) := by
  obtain ⟨α, hα⟩ := hsat
  cases hval : α i with
  | false =>
    left
    refine ⟨α, ?_⟩
    rw [Formula.eval_subst]
    have hupd : update α i false = α := by
      funext j
      simp only [update]
      by_cases h : j = i
      · subst h; simp [hval]
      · simp [h]
    rw [hupd]
    exact hα
  | true =>
    right
    refine ⟨α, ?_⟩
    rw [Formula.eval_subst]
    have hupd : update α i true = α := by
      funext j
      simp only [update]
      by_cases h : j = i
      · subst h; simp [hval]
      · simp [h]
    rw [hupd]
    exact hα

/-- Iterative substitution of the first `k` variables `{0, ..., k - 1}` according to `α`. -/
def substPrefix {n : Nat} (φ : Formula n) (α : Fin n → Bool) : (k : Nat) → k ≤ n → Formula n
  | 0, _ => φ
  | k + 1, hk => (substPrefix φ α k (Nat.le_of_succ_le hk)).subst ⟨k, hk⟩ (α ⟨k, hk⟩)

/-- Evaluating `substPrefix φ α k` under `β` equals evaluating `φ` under the merged
    assignment that uses `α` on `< k` and `β` on `≥ k`. -/
theorem eval_substPrefix {n : Nat} (φ : Formula n) (α β : Fin n → Bool)
    (k : Nat) (hk : k ≤ n) :
    (substPrefix φ α k hk).eval β =
    φ.eval (fun j => if j.val < k then α j else β j) := by
  induction k generalizing β with
  | zero =>
    simp [substPrefix]
  | succ k ih =>
    simp only [substPrefix, Formula.eval_subst]
    rw [ih]
    congr 1
    funext j
    simp only [update]
    by_cases hlt : j.val < k
    · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt']
    · by_cases heq : j.val = k
      · have hfin : j = ⟨k, hk⟩ := Fin.ext heq
        simp [hfin]
      · have hnlt' : ¬ j.val < k + 1 := by omega
        have hne : j ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        simp [hlt, hnlt', hne]

/-- Greedy self-reduction loop computing `(ψ_k, partial assignment on 0..k-1)`
    using `decideSAT` once per variable `0, ..., k - 1`. -/
def selfReduceAux {n : Nat} (decideSAT : Formula n → Bool) (φ : Formula n) :
    (k : Nat) → k ≤ n → Formula n × (Fin n → Bool)
  | 0, _ => (φ, fun _ => false)
  | k + 1, hk =>
    let (ψ, α) := selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)
    let b := !(decideSAT (ψ.subst ⟨k, hk⟩ false))
    (ψ.subst ⟨k, hk⟩ b, update α ⟨k, hk⟩ b)

/-- The Weak Karp–Lipton search circuit `D_n`: given `decideSAT` and `φ`,
    returns a candidate satisfying assignment `Fin n → Bool`. -/
def findAssignment {n : Nat} (decideSAT : Formula n → Bool) (φ : Formula n) : Fin n → Bool :=
  (selfReduceAux decideSAT φ n (Nat.le_refl n)).2

/-- Loop invariant for `selfReduceAux`:
    at stage `k`, `ψ_k = substPrefix φ α_k k`, `ψ_k` is satisfiable, and for every
    satisfying assignment `γ` of `φ` that agrees with `α_k` on `< j` (for `j < k`),
    `α_k j = false` whenever `γ j = false` (lexicographic minimality!). -/
theorem selfReduceAux_inv {n : Nat} {decideSAT : Formula n → Bool}
    (hdec : IsSATDecider decideSAT) {φ : Formula n} (hsat : Satisfiable φ)
    (k : Nat) (hk : k ≤ n) :
    let res := selfReduceAux decideSAT φ k hk
    res.1 = substPrefix φ res.2 k hk ∧
    Satisfiable res.1 ∧
    (∀ γ : Fin n → Bool, φ.eval γ = true →
      ∀ j : Fin n, j.val < k → (∀ t : Fin n, t.val < j.val → res.2 t = γ t) →
        res.2 j = true → γ j = true) := by
  induction k with
  | zero =>
    refine ⟨rfl, hsat, fun _ _ j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    have ⟨hpref, hsat_k, hlex_k⟩ := ih (Nat.le_of_succ_le hk)
    have hpref_upd : ∀ (b : Bool), substPrefix φ (update (selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).2 ⟨k, hk⟩ b) k (Nat.le_of_succ_le hk) =
        substPrefix φ (selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).2 k (Nat.le_of_succ_le hk) := by
      intro b
      have haux : ∀ (m : Nat) (hm : m ≤ n), m ≤ k →
          substPrefix φ (update (selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).2 ⟨k, hk⟩ b) m hm =
          substPrefix φ (selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).2 m hm := by
        intro m hm hmk
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [substPrefix, ihm (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmk)]
          have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨k, hk⟩ := by
            intro heq
            have : m = k := congrArg Fin.val heq
            omega
          simp [update, hne]
      exact haux k (Nat.le_of_succ_le hk) (Nat.le_refl k)
    refine ⟨?_, ?_, ?_⟩
    · simp only [selfReduceAux, substPrefix]
      rw [hpref_upd, ← hpref]
      simp [update]
    · simp only [selfReduceAux]
      cases hq : decideSAT ((selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).1.subst ⟨k, hk⟩ false) with
      | true =>
        simp only [Bool.not_true]
        exact (hdec _).mp hq
      | false =>
        simp only [Bool.not_false]
        have hnotf : ¬ Satisfiable ((selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).1.subst ⟨k, hk⟩ false) := by
          intro hf
          have ht := (hdec _).mpr hf
          rw [hq] at ht
          cases ht
        exact (satisfiable_subst_dichotomy hsat_k ⟨k, hk⟩).resolve_left hnotf
    · intro γ hγ j hj hagree hresj
      simp only [selfReduceAux] at hagree hresj
      by_cases hjk : j.val < k
      · have hne : j ≠ ⟨k, hk⟩ := fun h => by
          have : j.val = k := congrArg Fin.val h
          omega
        simp only [update, hne, ↓reduceIte] at hresj
        apply hlex_k γ hγ j hjk _ hresj
        intro t ht
        have htne : t ≠ ⟨k, hk⟩ := fun h => by
          have : t.val = k := congrArg Fin.val h
          omega
        have h := hagree t ht
        simp only [update, htne, ↓reduceIte] at h
        exact h
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by simp only; omega)
        subst hjeq
        simp only [update, ↓reduceIte] at hresj
        cases hgj : γ ⟨k, hk⟩ with
        | true => rfl
        | false =>
          exfalso
          have hsat_f : Satisfiable ((selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).1.subst ⟨k, hk⟩ false) := by
            refine ⟨γ, ?_⟩
            rw [Formula.eval_subst, hpref, eval_substPrefix]
            have hmerge : (fun t : Fin n => if t.val < k then (selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).2 t else update γ ⟨k, hk⟩ false t) = γ := by
              funext t
              by_cases htk : t.val < k
              · simp only [htk, ↓reduceIte]
                have htne : t ≠ ⟨k, hk⟩ := fun h => by
                  have : t.val = k := congrArg Fin.val h
                  omega
                have h := hagree t htk
                simp only [update, htne, ↓reduceIte] at h
                exact h
              · simp only [htk, ↓reduceIte, update]
                by_cases hti : t = ⟨k, hk⟩
                · rw [hti, hgj]; simp
                · simp [hti]
            rw [hmerge]
            exact hγ
          have ht : decideSAT ((selfReduceAux decideSAT φ k (Nat.le_of_succ_le hk)).1.subst ⟨k, hk⟩ false) = true := (hdec _).mpr hsat_f
          rw [ht] at hresj
          cases hresj

/-- **Weak Karp–Lipton Theorem (Correctness)**:
    If `decideSAT` decides satisfiability on `Formula n`, then for every satisfiable `φ`,
    `findAssignment decideSAT φ` is a satisfying assignment of `φ`. -/
theorem weak_karp_lipton_correct {n : Nat} {decideSAT : Formula n → Bool}
    (hdec : IsSATDecider decideSAT) {φ : Formula n} (hsat : Satisfiable φ) :
    φ.eval (findAssignment decideSAT φ) = true := by
  have ⟨hpref, ⟨β, hβ⟩, _⟩ := selfReduceAux_inv hdec hsat n (Nat.le_refl n)
  rw [hpref, eval_substPrefix] at hβ
  have heq : (fun j : Fin n => if j.val < n then (selfReduceAux decideSAT φ n (Nat.le_refl n)).2 j else β j) =
      findAssignment decideSAT φ := by
    funext j
    simp [j.isLt, findAssignment]
  rw [heq] at hβ
  exact hβ

/-- **Lexicographic Minimality (Exercise C12(a))**:
    `findAssignment decideSAT φ` is the lexicographically smallest satisfying assignment
    of `φ`: on the first coordinate `j` where any satisfying assignment `γ` disagrees
    with `findAssignment decideSAT φ`, `findAssignment` has `false` and `γ` has `true`. -/
theorem weak_karp_lipton_lex_min {n : Nat} {decideSAT : Formula n → Bool}
    (hdec : IsSATDecider decideSAT) {φ : Formula n} (hsat : Satisfiable φ)
    (γ : Fin n → Bool) (hγ : φ.eval γ = true)
    (j : Fin n) (hagree : ∀ t : Fin n, t.val < j.val → findAssignment decideSAT φ t = γ t) :
    findAssignment decideSAT φ j = true → γ j = true :=
  (selfReduceAux_inv hdec hsat n (Nat.le_refl n)).2.2 γ hγ j j.isLt hagree

#print axioms Formula.eval_subst
#print axioms weak_karp_lipton_correct
#print axioms weak_karp_lipton_lex_min

end ComplexityTheory.WeakKarpLipton
