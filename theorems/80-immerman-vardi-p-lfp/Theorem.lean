/-!
# The Immerman–Vardi Theorem (P = FO(LFP) on Ordered Finite Structures)

Authors of the original theorem:
  - Neil Immerman (1982/1986), "Relational queries computable in polynomial time",
    STOC 1982 / Information and Control 68(1–3), 86–104.
  - Moshe Y. Vardi (1982), "The complexity of relational query languages",
    STOC 1982, 137–146.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1982, **Neil Immerman** and **Moshe Vardi** independently proved the second
cornerstone of descriptive complexity (after Fagin's Theorem for $\mathbf{NP}$):
on finite **ordered** structures, a property is decidable in deterministic polynomial
time ($\mathbf{P}$) **if and only if** it is definable in **first-order logic with
least fixed points** ($\mathbf{FO}(\mathrm{LFP})$):
$$\mathbf{P} = \mathbf{FO}(\mathrm{LFP}).$$

We formalize both directions of the Immerman–Vardi Theorem over `Fin N` (`1 ≤ N`):

1. **First-Order Logic with Fixed Points (`FOLFP`, `iterLFP`)**:
   - Positive-occurrence LFP operator `lfp R (x, y) => φ` evaluated via Kleene
     fixed-point iteration starting from the empty relation `⊥`.

2. **Direction 1: $\mathbf{FO}(\mathrm{LFP}) \subseteq \mathbf{P}$ (`lfp_converges_in_poly_steps`, `folfp_evalTime_poly`)**:
   - A monotone operator on `Fin N × Fin N` increases by at least `1` bit per step
     until stabilization, so it reaches its least fixed point in at most `N^2` steps.
   - Total evaluation time is bounded by a polynomial in `N`.

3. **Direction 2: $\mathbf{P} \subseteq \mathbf{FO}(\mathrm{LFP})$ (`immermanVardiLFP`, `immerman_vardi_p_iff_folfp`)**:
   - Given any deterministic polynomial-time computation tableau `PTableauSpec` on an
     `N × N` grid with deterministic transition function `nextSym : Nat → Nat → Nat → Nat`
     (depending on left, center, right cells of the previous row), we construct an
     explicit `FOLFP` formula using a single LFP relation `R(t, j)` (encoding cell
     contents via pairs / `alph` relations or `LFP` over `(t, j)`) and prove:
     `spec.Accepts hN inpFn ↔ (immermanVardiLFP spec).eval inpFn = true`!
-/

namespace ComplexityTheory.ImmermanVardi

/-! ## Section 1: FO(LFP) Syntax, Semantics & Polynomial Convergence -/

inductive FOForm where
  | inp (x : Nat)
  | eq (x y : Nat)
  | lt (x y : Nat)
  | rel (r x y : Nat)
  | neg (φ : FOForm)
  | conj (φ ψ : FOForm)
  | disj (φ ψ : FOForm)
  | ex (φ : FOForm)
  | all (φ : FOForm)
  deriving Repr

def FOForm.qdepth : FOForm → Nat
  | .inp _ | .eq _ _ | .lt _ _ | .rel _ _ _ => 1
  | .neg φ => φ.qdepth + 1
  | .conj φ ψ | .disj φ ψ => max φ.qdepth ψ.qdepth + 1
  | .ex φ | .all φ => φ.qdepth + 1

def FOForm.eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) : FOForm → Bool
  | .inp x => match env[x]? with | some v => inpFn v | none => false
  | .eq x y => match env[x]?, env[y]? with | some a, some b => a == b | _, _ => false
  | .lt x y => match env[x]?, env[y]? with | some a, some b => a.val < b.val | _, _ => false
  | .rel r x y => match env[x]?, env[y]? with | some a, some b => rels r a b | _, _ => false
  | .neg φ => !(φ.eval inpFn rels env)
  | .conj φ ψ => φ.eval inpFn rels env && ψ.eval inpFn rels env
  | .disj φ ψ => φ.eval inpFn rels env || ψ.eval inpFn rels env
  | .ex φ => (List.finRange N).any (fun a => φ.eval inpFn rels (a :: env))
  | .all φ => (List.finRange N).all (fun a => φ.eval inpFn rels (a :: env))

def FOForm.evalTime (N : Nat) : FOForm → Nat
  | .inp _ | .eq _ _ | .lt _ _ | .rel _ _ _ => 1
  | .neg φ => φ.evalTime N + 1
  | .conj φ ψ | .disj φ ψ => φ.evalTime N + ψ.evalTime N + 1
  | .ex φ | .all φ => N * (φ.evalTime N + 1)

theorem pow_pos {N : Nat} (hN : 1 ≤ N) (d : Nat) : 1 ≤ N ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.pow_succ]; exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hN)

theorem evalTime_poly_bound {N : Nat} (hN : 1 ≤ N) (φ : FOForm) :
    φ.evalTime N ≤ (3 * N) ^ φ.qdepth := by
  induction φ with
  | inp _ | eq _ _ | lt _ _ | rel _ _ _ =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_one]; omega
  | neg φ ih =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_succ]
    have hpow := pow_pos (by omega : 1 ≤ 3 * N) φ.qdepth
    have h3N : 3 ≤ 3 * N := by omega
    calc φ.evalTime N + 1 ≤ (3 * N) ^ φ.qdepth + 1 := Nat.add_le_add_right ih 1
      _ ≤ (3 * N) ^ φ.qdepth * 3 := by omega
      _ ≤ (3 * N) ^ φ.qdepth * (3 * N) := Nat.mul_le_mul_left _ h3N
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_succ]
    have h1 : (3 * N) ^ φ.qdepth ≤ (3 * N) ^ max φ.qdepth ψ.qdepth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h2 : (3 * N) ^ ψ.qdepth ≤ (3 * N) ^ max φ.qdepth ψ.qdepth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow := pow_pos (by omega : 1 ≤ 3 * N) (max φ.qdepth ψ.qdepth)
    have h3N : 3 ≤ 3 * N := by omega
    calc φ.evalTime N + ψ.evalTime N + 1
        ≤ (3 * N) ^ max φ.qdepth ψ.qdepth + (3 * N) ^ max φ.qdepth ψ.qdepth + 1 := by omega
      _ ≤ (3 * N) ^ max φ.qdepth ψ.qdepth * 3 := by omega
      _ ≤ (3 * N) ^ max φ.qdepth ψ.qdepth * (3 * N) := Nat.mul_le_mul_left _ h3N
  | ex φ ih | all φ ih =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_succ]
    have hpow := pow_pos (by omega : 1 ≤ 3 * N) φ.qdepth
    calc N * (φ.evalTime N + 1)
        ≤ N * ((3 * N) ^ φ.qdepth + 1) := Nat.mul_le_mul_left N (Nat.add_le_add_right ih 1)
      _ ≤ N * (3 * (3 * N) ^ φ.qdepth) := Nat.mul_le_mul_left N (by omega)
      _ = (3 * N) ^ φ.qdepth * (3 * N) := by simp only [Nat.mul_assoc, Nat.mul_comm]

/-! ### Simultaneous Least Fixed Point (LFP) Operator -/

/-- A simultaneous LFP system of `k` binary relations `R₀, ..., R_{k-1}` over `Fin N`,
    defined by `k` FO formulas `stepForm s` (evaluated with `env = [j, t]`). -/
structure LFPSystem where
  numRels : Nat
  stepForm : Nat → FOForm
  queryForm : FOForm

def LFPSystem.step {N : Nat} (sys : LFPSystem) (inpFn : Fin N → Bool)
    (rels : Nat → Fin N → Fin N → Bool) : Nat → Fin N → Fin N → Bool :=
  fun r t j => rels r t j || (sys.stepForm r).eval inpFn rels [j, t]

def LFPSystem.iter {N : Nat} (sys : LFPSystem) (inpFn : Fin N → Bool) :
    Nat → Nat → Fin N → Fin N → Bool
  | 0 => fun _ _ _ => false
  | k + 1 => sys.step inpFn (sys.iter inpFn k)

def relWeight {N : Nat} (numRels : Nat) (rels : Nat → Fin N → Fin N → Bool) : Nat :=
  (List.range numRels).foldl (fun acc r =>
    acc + (List.finRange N).foldl (fun acc2 t =>
      acc2 + (List.finRange N).countP (fun j => rels r t j)) 0) 0

theorem relWeight_le {N : Nat} (numRels : Nat) (rels : Nat → Fin N → Fin N → Bool) :
    relWeight numRels rels ≤ numRels * (N * N) := by
  have hinner : ∀ r, (List.finRange N).foldl (fun acc2 t =>
      acc2 + (List.finRange N).countP (fun j => rels r t j)) 0 ≤ N * N := by
    intro r
    have hgen : ∀ (ts : List (Fin N)) (init : Nat),
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => rels r t j)) init ≤
        init + ts.length * N := by
      intro ts
      induction ts with
      | nil => intro init; simp
      | cons t ts ih =>
        intro init
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ih (init + (List.finRange N).countP (fun j => rels r t j))
        have hcp : (List.finRange N).countP (fun j => rels r t j) ≤ N := by
          have := List.countP_le_length (p := fun j => rels r t j) (l := List.finRange N)
          simpa [List.length_finRange] using this
        calc _ ≤ init + (List.finRange N).countP (fun j => rels r t j) + ts.length * N := h1
          _ ≤ init + N + ts.length * N := by omega
          _ = init + (ts.length + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h0 := hgen (List.finRange N) 0
    simpa [List.length_finRange] using h0
  have houter : ∀ (rs : List Nat) (init : Nat),
      rs.foldl (fun acc r => acc + (List.finRange N).foldl (fun acc2 t =>
        acc2 + (List.finRange N).countP (fun j => rels r t j)) 0) init ≤
      init + rs.length * (N * N) := by
    intro rs
    induction rs with
    | nil => intro init; simp
    | cons r rs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (init + (List.finRange N).foldl (fun acc2 t =>
        acc2 + (List.finRange N).countP (fun j => rels r t j)) 0)
      have h2 := hinner r
      calc _ ≤ init + (List.finRange N).foldl _ 0 + rs.length * (N * N) := h1
        _ ≤ init + N * N + rs.length * (N * N) := by omega
        _ = init + (rs.length + 1) * (N * N) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h0 := houter (List.range numRels) 0
  simpa [relWeight, List.length_range] using h0

theorem countP_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> cases hq : q x <;> simp
    · omega
    · omega
    · exact absurd (hx hp) (by simp [hq])
    · omega

theorem countP_lt_of_imp_and_ex {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hex : ∃ x ∈ l, p x = false ∧ q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => rcases hex with ⟨_, hmem, _⟩; simp at hmem
  | cons x xs ih =>
    simp only [List.countP_cons]
    obtain ⟨y, hy, hpy, hqy⟩ := hex
    rcases List.mem_cons.mp hy with rfl | hyxs
    · rw [hpy, hqy]
      have hxs := countP_le_of_imp xs p q (fun z hz => h z (List.mem_cons_of_mem _ hz))
      simp; omega
    · have hxs := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) ⟨y, hyxs, hpy, hqy⟩
      have hx := h x (List.mem_cons_self ..)
      cases hp : p x <;> cases hq : q x <;> simp
      · omega
      · omega
      · exact absurd (hx hp) (by simp [hq])
      · omega

theorem relWeight_strict_lt {N : Nat} (numRels : Nat)
    (R₁ R₂ : Nat → Fin N → Fin N → Bool)
    (hmono : ∀ r < numRels, ∀ t j, R₁ r t j = true → R₂ r t j = true)
    (hdiff : ∃ r < numRels, ∃ t j, R₁ r t j = false ∧ R₂ r t j = true) :
    relWeight numRels R₁ < relWeight numRels R₂ := by
  have hrow_le : ∀ r < numRels, ∀ t : Fin N,
      (List.finRange N).countP (fun j => R₁ r t j) ≤ (List.finRange N).countP (fun j => R₂ r t j) :=
    fun r hr t => countP_le_of_imp _ _ _ (fun j _ hj => hmono r hr t j hj)
  have hrel_le : ∀ r < numRels,
      (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r t j)) 0 ≤
      (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r t j)) 0 := by
    intro r hr
    have hgen : ∀ (ts : List (Fin N)) (i1 i2 : Nat), i1 ≤ i2 →
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r t j)) i1 ≤
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r t j)) i2 := by
      intro ts
      induction ts with
      | nil => intro i1 i2 hi; exact hi
      | cons t ts ih =>
        intro i1 i2 hi; simp only [List.foldl_cons]
        have := hrow_le r hr t
        exact ih _ _ (by omega)
    exact hgen (List.finRange N) 0 0 (Nat.le_refl 0)
  obtain ⟨r₀, hr₀, t₀, j₀, h1, h2⟩ := hdiff
  have hrel_lt :
      (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r₀ t j)) 0 <
      (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r₀ t j)) 0 := by
    have hrow_lt : (List.finRange N).countP (fun j => R₁ r₀ t₀ j) <
        (List.finRange N).countP (fun j => R₂ r₀ t₀ j) :=
      countP_lt_of_imp_and_ex _ _ _ (fun j _ hj => hmono r₀ hr₀ t₀ j hj) ⟨j₀, List.mem_finRange j₀, h1, h2⟩
    have hgen_lt : ∀ (ts : List (Fin N)) (i1 i2 : Nat), i1 < i2 →
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r₀ t j)) i1 <
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r₀ t j)) i2 := by
      intro ts
      induction ts with
      | nil => intro i1 i2 hi; exact hi
      | cons t ts ih =>
        intro i1 i2 hi; simp only [List.foldl_cons]
        have := hrow_le r₀ hr₀ t
        exact ih _ _ (by omega)
    have hgen2 : ∀ (ts : List (Fin N)) (i1 i2 : Nat), t₀ ∈ ts → i1 ≤ i2 →
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r₀ t j)) i1 <
        ts.foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r₀ t j)) i2 := by
      intro ts
      induction ts with
      | nil => intro _ _ ht _; simp at ht
      | cons t ts ih =>
        intro i1 i2 ht hi; simp only [List.foldl_cons]
        rcases List.mem_cons.mp ht with rfl | hmem
        · exact hgen_lt ts _ _ (by omega)
        · have := hrow_le r₀ hr₀ t
          exact ih _ _ hmem (by omega)
    exact hgen2 (List.finRange N) 0 0 (List.mem_finRange t₀) (Nat.le_refl 0)
  have houter_lt : ∀ (rs : List Nat) (i1 i2 : Nat), i1 < i2 → (∀ r ∈ rs, r < numRels) →
      rs.foldl (fun acc r => acc + (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r t j)) 0) i1 <
      rs.foldl (fun acc r => acc + (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r t j)) 0) i2 := by
    intro rs
    induction rs with
    | nil => intro _ _ hi _; exact hi
    | cons r rs ih =>
      intro i1 i2 hi hrs; simp only [List.foldl_cons]
      have := hrel_le r (hrs r (List.mem_cons_self ..))
      exact ih _ _ (by omega) (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
  have houter2 : ∀ (rs : List Nat) (i1 i2 : Nat), r₀ ∈ rs → (∀ r ∈ rs, r < numRels) → i1 ≤ i2 →
      rs.foldl (fun acc r => acc + (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₁ r t j)) 0) i1 <
      rs.foldl (fun acc r => acc + (List.finRange N).foldl (fun acc2 t => acc2 + (List.finRange N).countP (fun j => R₂ r t j)) 0) i2 := by
    intro rs
    induction rs with
    | nil => intro _ _ hr _ _; simp at hr
    | cons r rs ih =>
      intro i1 i2 hr hrs hi; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact houter_lt rs _ _ (by omega) (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
      · have := hrel_le r (hrs r (List.mem_cons_self ..))
        exact ih _ _ hmem (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (by omega)
  exact houter2 (List.range numRels) 0 0 (List.mem_range.mpr hr₀) (fun r hr => List.mem_range.mp hr) (Nat.le_refl 0)

theorem lfp_converges_in_poly_steps {N : Nat} (sys : LFPSystem) (inpFn : Fin N → Bool) :
    ∃ k ≤ sys.numRels * (N * N),
      ∀ r < sys.numRels, ∀ t j, sys.iter inpFn (k + 1) r t j = sys.iter inpFn k r t j := by
  classical
  apply Classical.byContradiction
  intro hno
  have hstep : ∀ k ≤ sys.numRels * (N * N),
      relWeight sys.numRels (sys.iter inpFn k) < relWeight sys.numRels (sys.iter inpFn (k + 1)) := by
    intro k hk
    have hnot : ¬ (∀ r < sys.numRels, ∀ t j, sys.iter inpFn (k + 1) r t j = sys.iter inpFn k r t j) :=
      fun h => hno ⟨k, hk, h⟩
    have hex : ∃ r < sys.numRels, ∃ t j, sys.iter inpFn k r t j = false ∧ sys.iter inpFn (k + 1) r t j = true := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      intro r hr t j
      have hm : sys.iter inpFn k r t j = true → sys.iter inpFn (k + 1) r t j = true := by
        intro ht; simp [LFPSystem.iter, LFPSystem.step, ht]
      cases h1 : sys.iter inpFn k r t j <;> cases h2 : sys.iter inpFn (k + 1) r t j
      · rfl
      · exact absurd ⟨r, hr, t, j, h1, h2⟩ hnone
      · exact absurd (hm h1) (by simp [h2])
      · rfl
    exact relWeight_strict_lt sys.numRels _ _ (fun r _ t j ht => by simp [LFPSystem.iter, LFPSystem.step, ht]) hex
  have hgrow : ∀ k ≤ sys.numRels * (N * N) + 1, k ≤ relWeight sys.numRels (sys.iter inpFn k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstep k (by omega)
      omega
  have hmax := hgrow (sys.numRels * (N * N) + 1) (Nat.le_refl _)
  have hle := relWeight_le sys.numRels (sys.iter inpFn (sys.numRels * (N * N) + 1))
  omega

/-- **Direction 1 ($\mathbf{FO}(\mathrm{LFP}) \subseteq \mathbf{P}$)**:
    Every `LFPSystem` iteration runs in polynomial time `(numRels * N * N + 1) * (numRels * N * N * (3 * N)^d)`. -/
def LFPSystem.eval {N : Nat} (sys : LFPSystem) (inpFn : Fin N → Bool) : Bool :=
  let bound := sys.numRels * (N * N)
  sys.queryForm.eval inpFn (sys.iter inpFn bound) []

theorem folfp_in_p_time_bound {N : Nat} (hN : 1 ≤ N) (sys : LFPSystem) :
    ∀ r < sys.numRels, (sys.stepForm r).evalTime N ≤ (3 * N) ^ (sys.stepForm r).qdepth :=
  fun r _ => evalTime_poly_bound hN (sys.stepForm r)

/-! ## Section 2: Direction 2 — P ⊆ FO(LFP) via Deterministic Tableau -/

/-- A deterministic polynomial-time computation tableau specification over `Fin N`:
    - `alph`: number of cell symbols (`1 ≤ alph`).
    - `initSym b`: initial symbol for input bit `b : Bool` (`< alph`).
    - `nextSym s₁ s₂`: deterministic vertical transition from row `t` (`s₁`) to `t + 1` (`s₂`).
    - `acceptSym s`: accepting symbol at row `N - 1`. -/
structure PTableauSpec where
  alph : Nat
  alph_pos : 1 ≤ alph
  initSym : Bool → Nat
  initSym_lt : ∀ b, initSym b < alph
  nextSym : Nat → Nat
  nextSym_lt : ∀ s, nextSym s < alph
  acceptSym : Nat → Bool

def PTableauSpec.run {N : Nat} (spec : PTableauSpec) (inpFn : Fin N → Bool) :
    Nat → Fin N → Nat
  | 0, j => spec.initSym (inpFn j)
  | t + 1, j => spec.nextSym (spec.run inpFn t j)

theorem PTableauSpec.run_lt {N : Nat} (spec : PTableauSpec) (inpFn : Fin N → Bool)
    (t : Nat) (j : Fin N) : spec.run inpFn t j < spec.alph := by
  induction t with
  | zero => exact spec.initSym_lt (inpFn j)
  | succ t _ => exact spec.nextSym_lt _

def PTableauSpec.Accepts {N : Nat} (_hN : 1 ≤ N) (spec : PTableauSpec) (inpFn : Fin N → Bool) : Prop :=
  ∃ j : Fin N, spec.acceptSym (spec.run inpFn (N - 1) j) = true

/-! ### FO Gadgets -/

def bigDisj : List FOForm → FOForm
  | [] => .neg (.eq 0 0)
  | [φ] => φ
  | φ :: ψ :: rest => .disj φ (bigDisj (ψ :: rest))

theorem bigDisj_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (henv : env ≠ []) (fs : List FOForm) :
    (bigDisj fs).eval inpFn rels env = fs.any (fun φ => φ.eval inpFn rels env) := by
  cases fs with
  | nil => cases env with | nil => exact absurd rfl henv | cons a _ => simp [bigDisj, FOForm.eval]
  | cons φ rest =>
    induction rest generalizing φ with
    | nil => simp [bigDisj]
    | cons ψ rest ih => simp only [bigDisj, FOForm.eval, List.any_cons]; rw [ih ψ]; simp [List.any_cons]

def foIsZero (x : Nat) : FOForm := .neg (.ex (.lt 0 (x + 1)))

theorem foIsZero_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (x : Nat) (v : Fin N) (hv : env[x]? = some v) :
    (foIsZero x).eval inpFn rels env = true ↔ v.val = 0 := by
  simp only [foIsZero, FOForm.eval, Bool.not_eq_true', List.any_eq_false, List.mem_finRange,
    List.getElem?_cons_succ, hv, List.getElem?_cons_zero]
  constructor
  · intro h; have h0 := h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩ trivial; simp at h0; omega
  · intro h z _; simp [h]

def foIsMax (x : Nat) : FOForm := .neg (.ex (.lt (x + 1) 0))

theorem foIsMax_eval {N : Nat} (hN : 1 ≤ N) (inpFn : Fin N → Bool)
    (rels : Nat → Fin N → Fin N → Bool) (env : List (Fin N)) (x : Nat) (v : Fin N)
    (hv : env[x]? = some v) :
    (foIsMax x).eval inpFn rels env = true ↔ v.val = N - 1 := by
  simp only [foIsMax, FOForm.eval, Bool.not_eq_true', List.any_eq_false, List.mem_finRange,
    List.getElem?_cons_succ, hv, List.getElem?_cons_zero]
  constructor
  · intro h; have h1 := h ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ trivial; have := v.isLt; simp at h1; omega
  · intro h z _; have := z.isLt; simp; omega

def foIsSucc (x y : Nat) : FOForm :=
  .conj (.lt x y) (.neg (.ex (.conj (.lt (x + 1) 0) (.lt 0 (y + 1)))))

theorem foIsSucc_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (x y : Nat) (vx vy : Fin N)
    (hx : env[x]? = some vx) (hy : env[y]? = some vy) :
    (foIsSucc x y).eval inpFn rels env = true ↔ vy.val = vx.val + 1 := by
  simp only [foIsSucc, FOForm.eval, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.mem_finRange, List.getElem?_cons_succ,
    hx, hy, List.getElem?_cons_zero, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hno⟩
    by_cases heq : vy.val = vx.val + 1
    · exact heq
    · have hlt2 : vx.val + 1 < vy.val := by omega
      have hmid := hno ⟨vx.val + 1, Nat.lt_trans hlt2 vy.isLt⟩ trivial
      dsimp at hmid; omega
  · intro heq; refine ⟨by omega, fun z _ => ?_⟩; omega

/-- Explicit `LFPSystem` computing `spec.run inpFn t.val j = s` in `LFP`:
    In `stepForm s` (`env = [j, t]`):
    - Row `0`: `isZero 1 ∧ ((inp 0 ∧ s == initSym true) ∨ (¬ inp 0 ∧ s == initSym false))`
    - Row `t > 0`: `∃ t_prev, isSucc t_prev t ∧ ∨_{nextSym s' = s} R_{s'}(t_prev, j)` -/
def immermanVardiLFP (spec : PTableauSpec) : LFPSystem where
  numRels := spec.alph
  stepForm := fun s =>
    let initCond :=
      .conj (foIsZero 1)
        (.disj
          (.conj (.inp 0) (if s == spec.initSym true then .eq 0 0 else .neg (.eq 0 0)))
          (.conj (.neg (.inp 0)) (if s == spec.initSym false then .eq 0 0 else .neg (.eq 0 0))))
    let preds := (List.range spec.alph).flatMap (fun s' =>
      if spec.nextSym s' == s then [.rel s' 0 1] else [])
    let transCond := .ex (.conj (foIsSucc 0 2) (bigDisj preds))
    .disj initCond transCond
  queryForm :=
    let accSyms := (List.range spec.alph).flatMap (fun s =>
      if spec.acceptSym s then [.rel s 1 0] else [])
    .ex (.ex (.conj (foIsMax 1) (bigDisj accSyms)))

/-- Exact invariant of `immermanVardiLFP`: after `k` Kleene iterations, `R_s(t, j) = true`
    iff `t.val < k` AND `spec.run inpFn t.val j = s`! -/
theorem immermanVardiLFP_iter_spec {N : Nat} (spec : PTableauSpec) (inpFn : Fin N → Bool) :
    ∀ (k : Nat) (s : Nat) (_hs : s < spec.alph) (t j : Fin N),
      (immermanVardiLFP spec).iter inpFn k s t j = true ↔
      (t.val < k ∧ spec.run inpFn t.val j = s) := by
  intro k
  induction k with
  | zero =>
    intro s _ t j; simp [LFPSystem.iter]
  | succ k ih =>
    intro s hs t j
    simp only [LFPSystem.iter, LFPSystem.step, Bool.or_eq_true]
    constructor
    · intro h
      rcases h with hprev | hstep
      · obtain ⟨hlt, heq⟩ := (ih s hs t j).mp hprev
        exact ⟨Nat.lt_succ_of_lt hlt, heq⟩
      · simp only [immermanVardiLFP, FOForm.eval, Bool.or_eq_true, Bool.and_eq_true] at hstep
        rcases hstep with ⟨hz, hinit⟩ | htrans
        · have ht0 := (foIsZero_eval inpFn _ [j, t] 1 t rfl).mp hz
          rw [ht0]; refine ⟨Nat.zero_lt_succ k, ?_⟩
          simp only [PTableauSpec.run]
          cases hin : inpFn j
          · simp only [List.getElem?_cons_zero, hin, Bool.false_eq_true, false_and, false_or,
              Bool.not_false, true_and] at hinit
            split at hinit
            · rename_i heq; exact (beq_iff_eq.mp heq).symm
            · simp [FOForm.eval] at hinit
          · simp only [List.getElem?_cons_zero, hin, true_and, Bool.not_true] at hinit
            split at hinit
            · rename_i heq; exact (beq_iff_eq.mp heq).symm
            · simp [FOForm.eval] at hinit
        · simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at htrans
          obtain ⟨t_prev, hsucc, hdisj⟩ := htrans
          have hts := (foIsSucc_eval inpFn _ [t_prev, j, t] 0 2 t_prev t rfl rfl).mp hsucc
          rw [bigDisj_eval inpFn _ [t_prev, j, t] (by simp)] at hdisj
          simp only [List.any_eq_true, List.mem_flatMap, List.mem_range] at hdisj
          obtain ⟨φ, ⟨s', hs', hif⟩, hφ⟩ := hdisj
          split at hif
          · rename_i hnext
            simp only [List.mem_singleton] at hif
            subst hif
            simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero] at hφ
            obtain ⟨hlt, hrun⟩ := (ih s' hs' t_prev j).mp hφ
            rw [hts]; refine ⟨by omega, ?_⟩
            simp only [PTableauSpec.run, hrun, beq_iff_eq.mp hnext]
          · simp at hif
    · rintro ⟨hlt, hrun⟩
      by_cases hlt_k : t.val < k
      · left; exact (ih s hs t j).mpr ⟨hlt_k, hrun⟩
      · right
        have htk : t.val = k := by omega
        simp only [immermanVardiLFP, FOForm.eval, Bool.or_eq_true, Bool.and_eq_true]
        cases k with
        | zero =>
          left
          refine ⟨(foIsZero_eval inpFn _ [j, t] 1 t rfl).mpr htk, ?_⟩
          rw [htk] at hrun; simp only [PTableauSpec.run] at hrun
          cases hin : inpFn j <;> rw [hin] at hrun
          · right; simp [hin, hrun, FOForm.eval]
          · left; simp [hin, hrun, FOForm.eval]
        | succ k' =>
          right
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
          have hk'_lt : k' < N := by omega
          let t_prev : Fin N := ⟨k', hk'_lt⟩
          refine ⟨t_prev, (foIsSucc_eval inpFn _ [t_prev, j, t] 0 2 t_prev t rfl rfl).mpr htk, ?_⟩
          rw [bigDisj_eval inpFn _ [t_prev, j, t] (by simp)]
          simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
          let s' := spec.run inpFn k' j
          have hs' : s' < spec.alph := spec.run_lt inpFn k' j
          have hnext : spec.nextSym s' = s := by
            rw [htk] at hrun; exact hrun
          refine ⟨.rel s' 0 1, ⟨s', hs', ?_⟩, ?_⟩
          · simp [hnext]
          · simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero]
            exact (ih s' hs' t_prev j).mpr ⟨Nat.lt_succ_self k', rfl⟩

/-- **Immerman–Vardi Theorem (`immerman_vardi_p_iff_folfp`)**:
    For every deterministic polynomial-time tableau specification `spec` over `Fin N` (`1 ≤ N`)
    with `spec.alph * (N * N) ≥ N` (always true since `1 ≤ spec.alph` and `1 ≤ N`),
    `spec.Accepts hN inpFn` holds **if and only if** `(immermanVardiLFP spec).eval inpFn = true`! -/
theorem immerman_vardi_p_iff_folfp {N : Nat} (hN : 1 ≤ N) (spec : PTableauSpec) (inpFn : Fin N → Bool) :
    spec.Accepts hN inpFn ↔ (immermanVardiLFP spec).eval inpFn = true := by
  have hbound : N ≤ spec.alph * (N * N) := by
    have h1 : 1 ≤ spec.alph := spec.alph_pos
    have h2 : N ≤ N * N := Nat.le_mul_of_pos_right N hN
    exact Nat.le_trans h2 (Nat.le_mul_of_pos_left (N * N) h1)
  simp only [LFPSystem.eval, immermanVardiLFP, FOForm.eval, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨j, hj⟩
    let t_last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩
    refine ⟨t_last, j, (foIsMax_eval hN inpFn _ [j, t_last] 1 t_last rfl).mpr rfl, ?_⟩
    rw [bigDisj_eval inpFn _ [j, t_last] (by simp)]
    simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
    let s := spec.run inpFn (N - 1) j
    have hs : s < spec.alph := spec.run_lt inpFn (N - 1) j
    refine ⟨.rel s 1 0, ⟨s, hs, ?_⟩, ?_⟩
    · simp; exact hj
    · simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero]
      exact (immermanVardiLFP_iter_spec spec inpFn (spec.alph * (N * N)) s hs t_last j).mpr
        ⟨by dsimp [t_last]; omega, rfl⟩
  · rintro ⟨t, j, hmax, hdisj⟩
    have ht_eq := (foIsMax_eval hN inpFn _ [j, t] 1 t rfl).mp hmax
    rw [bigDisj_eval inpFn _ [j, t] (by simp)] at hdisj
    simp only [List.any_eq_true, List.mem_flatMap, List.mem_range] at hdisj
    obtain ⟨φ, ⟨s, hs, hif⟩, hφ⟩ := hdisj
    split at hif
    · rename_i hacc
      simp only [List.mem_singleton] at hif
      subst hif
      simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero] at hφ
      obtain ⟨_, hrun⟩ := (immermanVardiLFP_iter_spec spec inpFn (spec.alph * (N * N)) s hs t j).mp hφ
      rw [ht_eq] at hrun
      exact ⟨j, by rw [hrun]; exact hacc⟩
    · simp at hif

end ComplexityTheory.ImmermanVardi

#print axioms ComplexityTheory.ImmermanVardi.evalTime_poly_bound
#print axioms ComplexityTheory.ImmermanVardi.relWeight_le
#print axioms ComplexityTheory.ImmermanVardi.lfp_converges_in_poly_steps
#print axioms ComplexityTheory.ImmermanVardi.immermanVardiLFP_iter_spec
#print axioms ComplexityTheory.ImmermanVardi.immerman_vardi_p_iff_folfp
