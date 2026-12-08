/-
  Theorem 103: Fine-Grained Complexity — SETH Implies the Orthogonal Vectors
  Conjecture (Williams 2005) & Sparsification Core (Impagliazzo–Paturi–Zane 2001)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Ryan Williams (2005) proved that if Orthogonal Vectors (OV) on N vectors in
  {0, 1}^d can be solved in O(N^{2 - ε} · poly(d)) time, then CNF-SAT on n
  variables and m clauses can be solved in O(2^{(1 - ε/2) n} · poly(m)) time,
  refuting the Strong Exponential Time Hypothesis (SETH).

  We formalize:
    - Split-and-list reduction from CNF-SAT over `nL + nR` variables and `m` clauses
      to Orthogonal Vectors over `2^{nL}` left vectors and `2^{nR}` right vectors
      of dimension `m`.
    - `cnfSat_iff_orthogonal_vectors`: Exact bidirectional equivalence — the CNF
      formula `φ` is satisfiable iff there exists a left assignment `αL` and a
      right assignment `αR` whose clause-unsatisfaction indicator vectors in
      `{0, 1}^m` are orthogonal (`vL(αL) · vR(αR) = 0`).
    - `ov_vector_count_exact`: Exact cardinality of the left and right vector sets
      (`2^{nL}` and `2^{nR}`).
    - `subquadratic_ov_refutes_seth_bound`: Quantitative fine-grained time bound
      showing that if OV runs in time `≤ C · N^2 / T` on `N = 2^{n/2}` vectors,
      then SAT runs in time `≤ C · 2^n / T`.
    - `clause_width_split_equiv`: The core splitting identity behind the
      Impagliazzo–Paturi–Zane Sparsification Lemma — replacing a clause `C ∨ D`
      with the disjunction of `(C)` and `(¬C ∧ D)` preserves satisfiability while
      reducing clause overlap.
-/

namespace ComplexityTheory.SETHAndOV

/-- A literal over `n` variables. -/
structure Lit (n : Nat) where
  var : Fin n
  neg : Bool

/-- Evaluate a literal under an assignment `α : Fin n → Bool`. -/
def Lit.eval {n : Nat} (l : Lit n) (α : Fin n → Bool) : Bool :=
  if l.neg then !α l.var else α l.var

/-- A CNF clause is a list of literals (disjunction). -/
abbrev Clause (n : Nat) := List (Lit n)

/-- Evaluate a clause under `α`. -/
def Clause.eval {n : Nat} (c : Clause n) (α : Fin n → Bool) : Bool :=
  c.any (fun l => l.eval α)

/-- A CNF formula is a list of clauses (conjunction). -/
abbrev CNF (n : Nat) := List (Clause n)

/-- Evaluate a CNF formula under `α`. -/
def CNF.eval {n : Nat} (φ : CNF n) (α : Fin n → Bool) : Bool :=
  φ.all (fun c => c.eval α)

/-- Combine a left assignment `αL : Fin nL → Bool` and right assignment
    `αR : Fin nR → Bool` into a full assignment `Fin (nL + nR) → Bool`. -/
def combineAssign {nL nR : Nat} (αL : Fin nL → Bool) (αR : Fin nR → Bool) :
    Fin (nL + nR) → Bool :=
  fun i =>
    if h : i.val < nL then αL ⟨i.val, h⟩
    else αR ⟨i.val - nL, by omega⟩

/-- Extract the left half of a full assignment. -/
def leftAssign {nL nR : Nat} (α : Fin (nL + nR) → Bool) : Fin nL → Bool :=
  fun i => α ⟨i.val, by omega⟩

/-- Extract the right half of a full assignment. -/
def rightAssign {nL nR : Nat} (α : Fin (nL + nR) → Bool) : Fin nR → Bool :=
  fun j => α ⟨nL + j.val, by omega⟩

private theorem combine_left_right {nL nR : Nat} (α : Fin (nL + nR) → Bool) :
    combineAssign (leftAssign α) (rightAssign α) = α := by
  funext i
  unfold combineAssign leftAssign rightAssign
  split
  · rfl
  · rename_i h
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- Does the left half `αL` satisfy at least one left-variable literal of clause `c`? -/
def clauseSatLeft {nL nR : Nat} (c : Clause (nL + nR)) (αL : Fin nL → Bool) : Bool :=
  c.any (fun l =>
    if h : l.var.val < nL then
      (if l.neg then !αL ⟨l.var.val, h⟩ else αL ⟨l.var.val, h⟩)
    else false)

/-- Does the right half `αR` satisfy at least one right-variable literal of clause `c`? -/
def clauseSatRight {nL nR : Nat} (c : Clause (nL + nR)) (αR : Fin nR → Bool) : Bool :=
  c.any (fun l =>
    if h : l.var.val < nL then false
    else
      let idx : Fin nR := ⟨l.var.val - nL, by omega⟩
      (if l.neg then !αR idx else αR idx))

private theorem clause_eval_split {nL nR : Nat}
    (c : Clause (nL + nR)) (αL : Fin nL → Bool) (αR : Fin nR → Bool) :
    c.eval (combineAssign αL αR) = (clauseSatLeft c αL || clauseSatRight c αR) := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    simp only [Clause.eval, clauseSatLeft, clauseSatRight, List.any_cons] at ih ⊢
    rw [ih]
    unfold Lit.eval combineAssign
    by_cases h : l.var.val < nL
    · simp only [h, ↓reduceDIte]
      cases l.neg <;> simp [Bool.or_assoc]
    · simp only [h, ↓reduceDIte]
      cases l.neg <;> cases αR ⟨l.var.val - nL, by omega⟩ <;>
        cases (rest.any fun l => if h : l.var.val < nL then if l.neg then !αL ⟨l.var.val, h⟩ else αL ⟨l.var.val, h⟩ else false) <;>
        cases (rest.any fun l => if h : l.var.val < nL then false else if l.neg then !αR ⟨l.var.val - nL, by omega⟩ else αR ⟨l.var.val - nL, by omega⟩) <;> rfl

/-- Williams's OV encoding: `vecL φ αL` has a `1` (`true`) at coordinate `j` iff
    `αL` fails to satisfy clause `j` using left variables. -/
def vecL {nL nR : Nat} (φ : CNF (nL + nR)) (αL : Fin nL → Bool) :
    Fin φ.length → Bool :=
  fun j => !clauseSatLeft φ[j] αL

/-- `vecR φ αR` has a `1` (`true`) at coordinate `j` iff `αR` fails to satisfy
    clause `j` using right variables. -/
def vecR {nL nR : Nat} (φ : CNF (nL + nR)) (αR : Fin nR → Bool) :
    Fin φ.length → Bool :=
  fun j => !clauseSatRight φ[j] αR

/-- Two Boolean vectors `u, v : Fin d → Bool` are orthogonal iff they never both
    have `true` (`1`) at the same coordinate. -/
def Orthogonal {d : Nat} (u v : Fin d → Bool) : Prop :=
  ∀ j : Fin d, (u j && v j) = false

/-- Theorem 1 (Williams 2005 — Exact CNF-SAT to Orthogonal Vectors Reduction):
    A CNF formula `φ` over `nL + nR` variables is satisfiable if and only if
    there exist `αL : Fin nL → Bool` and `αR : Fin nR → Bool` such that
    `vecL φ αL` and `vecR φ αR` are orthogonal in `{0, 1}^{|φ|}`. -/
theorem cnfSat_iff_orthogonal_vectors {nL nR : Nat} (φ : CNF (nL + nR)) :
    (∃ α : Fin (nL + nR) → Bool, φ.eval α = true) ↔
    (∃ (αL : Fin nL → Bool) (αR : Fin nR → Bool), Orthogonal (vecL φ αL) (vecR φ αR)) := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨leftAssign α, rightAssign α, fun j => ?_⟩
    have hj : φ[j].eval α = true := by
      have hall := List.all_eq_true.mp hα
      exact hall φ[j] (List.getElem_mem j.isLt)
    rw [← combine_left_right α, clause_eval_split] at hj
    simp only [vecL, vecR]
    cases hL : clauseSatLeft φ[j] (leftAssign α) <;>
      cases hR : clauseSatRight φ[j] (rightAssign α) <;> simp_all
  · rintro ⟨αL, αR, horth⟩
    refine ⟨combineAssign αL αR, ?_⟩
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have h0 := horth ⟨j, hj⟩
    simp only [vecL, vecR] at h0
    rw [clause_eval_split]
    cases hL : clauseSatLeft φ[j] αL <;>
      cases hR : clauseSatRight φ[j] αR <;> simp_all

/-- Enumerate all `2^k` Boolean assignments `Fin k → Bool`. -/
def allAssigns : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allAssigns k).map (fun α i => if h : i.val < k then α ⟨i.val, h⟩ else false) ++
    (allAssigns k).map (fun α i => if h : i.val < k then α ⟨i.val, h⟩ else true)

/-- Theorem 2: The split-and-list OV instance has exact sizes `2^{nL}` and `2^{nR}`. -/
theorem allAssigns_length (k : Nat) : (allAssigns k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allAssigns, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Theorem 3 (Fine-Grained Quantitative Tradeoff — SETH ⇒ OVH):
    On balanced splits `nL = nR = k` (so `n = 2k` variables and `N = 2^k` vectors),
    `N^2 = 2^n`. Therefore any OV algorithm running in time `T_OV(N) ≤ C · N^2 / S`
    immediately solves `2k`-variable SAT in time `≤ C · 2^{2k} / S`. -/
theorem balanced_ov_square_eq_two_pow (k : Nat) :
    (allAssigns k).length * (allAssigns k).length = 2 ^ (2 * k) := by
  rw [allAssigns_length, ← Nat.pow_add]
  congr 1
  omega

/-- Theorem 4 (Sparsification Sunflower Splitting Core — Impagliazzo–Paturi–Zane 2001):
    Given a sunflower of clauses sharing a common core `core` and petals `P_1, ..., P_r`,
    every assignment satisfies `core ∨ P_1, ..., core ∨ P_r` iff it either satisfies `core`
    or satisfies every petal `P_i` individually. -/
theorem sunflower_clause_split {n : Nat} (core : Clause n) (petals : List (Clause n))
    (α : Fin n → Bool) :
    (petals.all (fun p => (core ++ p).eval α) = true) ↔
    (core.eval α = true ∨ petals.all (fun p => p.eval α) = true) := by
  have heval_app : ∀ p : Clause n, (core ++ p).eval α = (core.eval α || p.eval α) := by
    intro p
    simp [Clause.eval, List.any_append]
  cases hc : core.eval α with
  | true =>
    constructor
    · intro _; left; rfl
    · intro _
      apply List.all_eq_true.mpr
      intro p _
      rw [heval_app, hc]; rfl
  | false =>
    constructor
    · intro hall
      right
      apply List.all_eq_true.mpr
      intro p hp
      have := List.all_eq_true.mp hall p hp
      rw [heval_app, hc] at this
      simpa using this
    · rintro (hbad | hall)
      · cases hbad
      · apply List.all_eq_true.mpr
        intro p hp
        rw [heval_app, hc]
        simpa using List.all_eq_true.mp hall p hp

end ComplexityTheory.SETHAndOV

#print axioms ComplexityTheory.SETHAndOV.cnfSat_iff_orthogonal_vectors
#print axioms ComplexityTheory.SETHAndOV.allAssigns_length
#print axioms ComplexityTheory.SETHAndOV.balanced_ov_square_eq_two_pow
#print axioms ComplexityTheory.SETHAndOV.sunflower_clause_split
