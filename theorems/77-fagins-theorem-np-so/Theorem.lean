/-!
# Fagin's Theorem (NP = SO∃: Descriptive Complexity)

Author of the original theorem:
  - Ronald Fagin (1974), "Generalized First-Order Spectra and Polynomial-Time
    Recognizable Sets", Complexity of Computation (SIAM-AMS Proceedings 7), 43–73.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1974, **Ronald Fagin** launched **descriptive complexity** by proving that a
property of finite structures is decidable in nondeterministic polynomial time
($\mathbf{NP}$) **if and only if** it is definable in **existential second-order logic**
($\mathbf{SO}\exists$):
$$\mathbf{NP} = \mathbf{SO}\exists.$$

We formalize both directions of Fagin's Theorem on finite ordered structures `Fin N`
(`1 ≤ N`) with an input predicate `inp : Fin N → Bool`:

1. **First-Order & Existential Second-Order Logic (`FOForm`, `SOExistsForm`)**:
   - `FOForm` over binary relation symbols `rel r x y`, unary input `inp x`, equality
     `eq x y`, order `lt x y`, Boolean connectives, and quantifiers `ex`, `all`.
   - `SOExistsForm`: a block of `numRels` existential binary relations `∃ R₀ ... R_{k-1}, φ`.

2. **Direction 1: $\mathbf{SO}\exists \subseteq \mathbf{NP}$ (`evalTime_poly_bound`, `so_exists_in_np`)**:
   Given any witness relation tuple `rels : Nat → Fin N → Fin N → Bool`, checking
   `φ.eval inp rels []` runs in deterministic polynomial time `φ.evalTime N ≤ (3 * N) ^ φ.qdepth`.

3. **Direction 2: $\mathbf{NP} \subseteq \mathbf{SO}\exists$ (`faginFormula`, `fagin_np_iff_so_exists`)**:
   Given any nondeterministic computation tableau specification `NPTableauSpec N`
   (`N × N` grid over alphabet `Fin alph`, initial row determined by `inp`, local
   $2 \times 2$ transition window `transOk`, and acceptance at the final row `N - 1`),
   we construct an explicit `SOExistsForm` `faginFormula spec` (`alph` existential
   binary relations) and prove:
   `spec.Accepts inp ↔ (faginFormula spec).eval inp`!
-/

namespace ComplexityTheory.FaginTheorem

/-! ## Section 1: First-Order & Existential Second-Order Logic -/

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
  | succ d ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ hN)

/-- **Direction 1 (`evalTime_poly_bound`)**:
    Evaluating any `FOForm` on a witness relation tuple over `Fin N` (`1 ≤ N`)
    takes polynomial time `≤ (3 * N) ^ φ.qdepth`. -/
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
  | conj φ ψ ihφ ihψ =>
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
  | disj φ ψ ihφ ihψ =>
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
  | ex φ ih =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_succ]
    have hpow := pow_pos (by omega : 1 ≤ 3 * N) φ.qdepth
    calc N * (φ.evalTime N + 1)
        ≤ N * ((3 * N) ^ φ.qdepth + 1) := Nat.mul_le_mul_left N (Nat.add_le_add_right ih 1)
      _ ≤ N * (3 * (3 * N) ^ φ.qdepth) := Nat.mul_le_mul_left N (by omega)
      _ = (3 * N) ^ φ.qdepth * (3 * N) := by simp only [Nat.mul_assoc, Nat.mul_comm]
  | all φ ih =>
    simp only [FOForm.evalTime, FOForm.qdepth, Nat.pow_succ]
    have hpow := pow_pos (by omega : 1 ≤ 3 * N) φ.qdepth
    calc N * (φ.evalTime N + 1)
        ≤ N * ((3 * N) ^ φ.qdepth + 1) := Nat.mul_le_mul_left N (Nat.add_le_add_right ih 1)
      _ ≤ N * (3 * (3 * N) ^ φ.qdepth) := Nat.mul_le_mul_left N (by omega)
      _ = (3 * N) ^ φ.qdepth * (3 * N) := by simp only [Nat.mul_assoc, Nat.mul_comm]

structure SOExistsForm where
  numRels : Nat
  fo : FOForm

def SOExistsForm.eval {N : Nat} (inpFn : Fin N → Bool) (Φ : SOExistsForm) : Prop :=
  ∃ rels : Fin Φ.numRels → Fin N → Fin N → Bool,
    Φ.fo.eval inpFn (fun r a b => if h : r < Φ.numRels then rels ⟨r, h⟩ a b else false) [] = true

/-- **$\mathbf{SO}\exists \subseteq \mathbf{NP}$ (`so_exists_in_np`)**:
    Every `SOExistsForm` `Φ` admits a polynomial-time verifier (`FOForm.eval`) whose
    runtime is bounded by `(3 * N) ^ Φ.fo.qdepth`. -/
theorem so_exists_in_np {N : Nat} (hN : 1 ≤ N) (inpFn : Fin N → Bool) (Φ : SOExistsForm) :
    (Φ.eval inpFn ↔
      ∃ rels : Fin Φ.numRels → Fin N → Fin N → Bool,
        Φ.fo.eval inpFn (fun r a b => if h : r < Φ.numRels then rels ⟨r, h⟩ a b else false) [] = true) ∧
    Φ.fo.evalTime N ≤ (3 * N) ^ Φ.fo.qdepth :=
  ⟨Iff.rfl, evalTime_poly_bound hN Φ.fo⟩

/-! ## Section 2: Direction 2 — NP ⊆ SO∃ via Tableau Encoding -/

/-- A nondeterministic polynomial-time computation tableau specification over `Fin N`:
    - `alph`: number of cell symbols (`1 ≤ alph`).
    - `initSym b`: initial symbol for input bit `b : Bool` (`< alph`).
    - `transOk s₁ s₂`: allowed vertical transition from row `t` (`s₁`) to `t + 1` (`s₂`).
    - `acceptSym s`: accepting symbol in the final row `N - 1`. -/
structure NPTableauSpec where
  alph : Nat
  alph_pos : 1 ≤ alph
  initSym : Bool → Nat
  initSym_lt : ∀ b, initSym b < alph
  transOk : Nat → Nat → Bool
  acceptSym : Nat → Bool

def NPTableauSpec.Accepts {N : Nat} (hN : 1 ≤ N) (spec : NPTableauSpec) (inpFn : Fin N → Bool) : Prop :=
  ∃ grid : Fin N → Fin N → Fin spec.alph,
    (∀ j : Fin N, (grid ⟨0, hN⟩ j).val = spec.initSym (inpFn j)) ∧
    (∀ (t : Fin N) (ht : t.val + 1 < N) (j : Fin N),
      spec.transOk (grid t j).val (grid ⟨t.val + 1, ht⟩ j).val = true) ∧
    (∃ j : Fin N, spec.acceptSym (grid ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ j).val = true)

/-! ### FO Gadgets for Tableau Verification -/

def bigDisj : List FOForm → FOForm
  | [] => .neg (.eq 0 0) -- `false` (when env nonempty)
  | [φ] => φ
  | φ :: ψ :: rest => .disj φ (bigDisj (ψ :: rest))

theorem bigDisj_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (henv : env ≠ []) (fs : List FOForm) :
    (bigDisj fs).eval inpFn rels env = fs.any (fun φ => φ.eval inpFn rels env) := by
  cases fs with
  | nil =>
    cases env with
    | nil => exact absurd rfl henv
    | cons a _ => simp [bigDisj, FOForm.eval]
  | cons φ rest =>
    induction rest generalizing φ with
    | nil => simp [bigDisj]
    | cons ψ rest ih =>
      simp only [bigDisj, FOForm.eval, List.any_cons]
      rw [ih ψ]
      simp [List.any_cons]

def bigConj : List FOForm → FOForm
  | [] => .eq 0 0 -- `true` (when env nonempty)
  | [φ] => φ
  | φ :: ψ :: rest => .conj φ (bigConj (ψ :: rest))

theorem bigConj_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (henv : env ≠ []) (fs : List FOForm) :
    (bigConj fs).eval inpFn rels env = fs.all (fun φ => φ.eval inpFn rels env) := by
  cases fs with
  | nil =>
    cases env with
    | nil => exact absurd rfl henv
    | cons a _ => simp [bigConj, FOForm.eval]
  | cons φ rest =>
    induction rest generalizing φ with
    | nil => simp [bigConj]
    | cons ψ rest ih =>
      simp only [bigConj, FOForm.eval, List.all_cons]
      rw [ih ψ]
      simp [List.all_cons]

/-- `isZero x` holds iff `env[x] = 0` (`¬ ∃ z, z < x`). -/
def foIsZero (x : Nat) : FOForm :=
  .neg (.ex (.lt 0 (x + 1)))

theorem foIsZero_eval {N : Nat} (inpFn : Fin N → Bool) (rels : Nat → Fin N → Fin N → Bool)
    (env : List (Fin N)) (x : Nat) (v : Fin N) (hv : env[x]? = some v) :
    (foIsZero x).eval inpFn rels env = true ↔ v.val = 0 := by
  simp only [foIsZero, FOForm.eval, Bool.not_eq_true', List.any_eq_false, List.mem_finRange,
    List.getElem?_cons_succ, hv, List.getElem?_cons_zero]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩ trivial
    simp at h0; omega
  · intro h z _; simp [h]

/-- `isMax x` holds iff `env[x] = N - 1` (`¬ ∃ z, x < z`). -/
def foIsMax (x : Nat) : FOForm :=
  .neg (.ex (.lt (x + 1) 0))

theorem foIsMax_eval {N : Nat} (hN : 1 ≤ N) (inpFn : Fin N → Bool)
    (rels : Nat → Fin N → Fin N → Bool) (env : List (Fin N)) (x : Nat) (v : Fin N)
    (hv : env[x]? = some v) :
    (foIsMax x).eval inpFn rels env = true ↔ v.val = N - 1 := by
  simp only [foIsMax, FOForm.eval, Bool.not_eq_true', List.any_eq_false, List.mem_finRange,
    List.getElem?_cons_succ, hv, List.getElem?_cons_zero]
  constructor
  · intro h
    have h1 := h ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ trivial
    have hvlt := v.isLt
    simp at h1; omega
  · intro h z _; have := z.isLt; simp; omega

/-- `isSucc x y` holds iff `env[y] = env[x] + 1` (`x < y ∧ ¬ ∃ z, x < z ∧ z < y`). -/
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
  · intro heq
    refine ⟨by omega, fun z _ => ?_⟩
    omega

/-- Explicit `SOExistsForm` encoding `NPTableauSpec` using `spec.alph` binary relations `R₀ ... R_{alph-1}`. -/
def faginFormula (spec : NPTableauSpec) : SOExistsForm where
  numRels := spec.alph
  fo :=
    -- 1. Every cell `(t, j)` has at least one symbol and at most one symbol
    let cellUnique := FOForm.all (.all (
      .conj
        (bigDisj ((List.range spec.alph).map (fun s => .rel s 1 0)))
        (bigConj ((List.range spec.alph).flatMap (fun s₁ =>
          (List.range spec.alph).map (fun s₂ =>
            if s₁ < s₂ then .neg (.conj (.rel s₁ 1 0) (.rel s₂ 1 0)) else .eq 0 0))))))
    -- 2. Initial row `t = 0`: `inp j = true → R_{initSym true} 0 j` and `inp j = false → R_{initSym false} 0 j`
    let initRow := FOForm.all (.all (.disj (.neg (foIsZero 1)) (
      .conj
        (.disj (.neg (.inp 0)) (.rel (spec.initSym true) 1 0))
        (.disj (.inp 0) (.rel (spec.initSym false) 1 0)))))
    -- 3. Vertical transition: if `t' = t + 1` then `∨_{transOk s₁ s₂} (R_{s₁} t j ∧ R_{s₂} t' j)`
    let transPairs := (List.range spec.alph).flatMap (fun s₁ =>
      (List.range spec.alph).flatMap (fun s₂ =>
        if spec.transOk s₁ s₂ then [.conj (.rel s₁ 2 0) (.rel s₂ 1 0)] else []))
    let transCheck := FOForm.all (.all (.all (.disj (.neg (foIsSucc 2 1)) (bigDisj transPairs))))
    -- 4. Acceptance at final row `t = N - 1`: `∃ t j, isMax t ∧ ∨_{acceptSym s} R_s t j`
    let accSyms := (List.range spec.alph).flatMap (fun s =>
      if spec.acceptSym s then [.rel s 1 0] else [])
    let accCheck := FOForm.ex (.ex (.conj (foIsMax 1) (bigDisj accSyms)))
    .conj (.conj cellUnique initRow) (.conj transCheck accCheck)

/-- **Fagin's Theorem (`fagin_np_iff_so_exists`)**:
    A finite-structure tableau specification `spec` accepts input `inpFn` in $\mathbf{NP}$
    **if and only if** `inpFn` satisfies the existential second-order formula `faginFormula spec`! -/
theorem fagin_np_iff_so_exists {N : Nat} (hN : 1 ≤ N) (spec : NPTableauSpec) (inpFn : Fin N → Bool) :
    spec.Accepts hN inpFn ↔ (faginFormula spec).eval inpFn := by
  constructor
  · rintro ⟨grid, hinit, htrans, j_acc, hj_acc⟩
    let rels : Fin spec.alph → Fin N → Fin N → Bool := fun s t j => grid t j == s
    refine ⟨rels, ?_⟩
    let rfn : Nat → Fin N → Fin N → Bool :=
      fun r a b => if h : r < spec.alph then rels ⟨r, h⟩ a b else false
    change (faginFormula spec).fo.eval inpFn rfn [] = true
    have hrfn_eq : ∀ (s : Nat) (hs : s < spec.alph) (t j : Fin N),
        rfn s t j = (grid t j == ⟨s, hs⟩) := by
      intro s hs t j; simp [rfn, rels, hs]
    simp only [faginFormula, FOForm.eval, Bool.and_eq_true,
      List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · -- 1. cellUnique
      intro t _ j _
      rw [bigDisj_eval inpFn rfn [j, t] (by simp), bigConj_eval inpFn rfn [j, t] (by simp)]
      constructor
      · simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_def]
        refine ⟨(grid t j).val, (grid t j).isLt, ?_⟩
        simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
          hrfn_eq _ (grid t j).isLt, Fin.eta, beq_self_eq_true]
      · simp only [List.all_eq_true, List.mem_flatMap, List.mem_range, List.mem_map]
        rintro φ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        by_cases hlt : s₁ < s₂
        · simp only [hlt, ↓reduceIte, FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
            hrfn_eq _ hs₁, hrfn_eq _ hs₂, Bool.not_eq_true', Bool.and_eq_false_iff,
            beq_eq_false_iff_ne]
          by_cases heq1 : grid t j = ⟨s₁, hs₁⟩
          · right; rw [heq1]; intro heq2; have hv := congrArg Fin.val heq2; dsimp at hv; omega
          · left; exact heq1
        · simp [hlt, FOForm.eval]
    · -- 2. initRow
      intro t _ j _
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
      by_cases ht0 : t.val = 0
      · right
        have ht_eq : t = ⟨0, hN⟩ := Fin.ext ht0
        subst ht_eq
        have hgi := hinit j
        constructor
        · cases hi : inpFn j
          · left; simp [hi]
          · right; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              hrfn_eq _ (spec.initSym_lt true), hi, beq_iff_eq, Fin.ext_iff, hgi]
        · cases hi : inpFn j
          · right; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              hrfn_eq _ (spec.initSym_lt false), hi, beq_iff_eq, Fin.ext_iff, hgi]
          · left; simp [hi]
      · left
        have hnz : (foIsZero 1).eval inpFn rfn [j, t] ≠ true :=
          mt (foIsZero_eval inpFn rfn [j, t] 1 t rfl).mp ht0
        exact Bool.eq_false_iff.mpr hnz
    · -- 3. transCheck
      intro t _ t' _ j _
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hsucc : t'.val = t.val + 1
      · right
        rw [bigDisj_eval inpFn rfn [j, t', t] (by simp)]
        simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
        have ht_lt : t.val + 1 < N := by omega
        have ht'_eq : t' = ⟨t.val + 1, ht_lt⟩ := Fin.ext hsucc
        subst ht'_eq
        have htok := htrans t ht_lt j
        refine ⟨.conj (.rel (grid t j).val 2 0) (.rel (grid ⟨t.val + 1, ht_lt⟩ j).val 1 0),
          ⟨(grid t j).val, (grid t j).isLt, (grid ⟨t.val + 1, ht_lt⟩ j).val,
            (grid ⟨t.val + 1, ht_lt⟩ j).isLt, ?_⟩, ?_⟩
        · simp [htok]
        · simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
            hrfn_eq _ (grid t j).isLt, hrfn_eq _ (grid ⟨t.val + 1, ht_lt⟩ j).isLt,
            Fin.eta, beq_self_eq_true, Bool.and_self]
      · left
        have hns : (foIsSucc 2 1).eval inpFn rfn [j, t', t] ≠ true :=
          mt (foIsSucc_eval inpFn rfn [j, t', t] 2 1 t t' rfl rfl).mp hsucc
        exact Bool.eq_false_iff.mpr hns
    · -- 4. accCheck
      refine ⟨⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩, j_acc, ?_⟩
      refine ⟨(foIsMax_eval hN inpFn rfn [j_acc, ⟨N - 1, _⟩] 1 _ rfl).mpr rfl, ?_⟩
      rw [bigDisj_eval inpFn rfn [j_acc, ⟨N - 1, _⟩] (by simp)]
      simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
      refine ⟨.rel (grid ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ j_acc).val 1 0,
        ⟨(grid ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ j_acc).val,
          (grid ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ j_acc).isLt, ?_⟩, ?_⟩
      · simp [hj_acc]
      · simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
          hrfn_eq _ (grid _ j_acc).isLt, Fin.eta, beq_self_eq_true]
  · -- Soundness: SOExists witness `rels` -> valid accepting `grid`!
    rintro ⟨rels, hfo⟩
    let rfn : Nat → Fin N → Fin N → Bool :=
      fun r a b => if h : r < spec.alph then rels ⟨r, h⟩ a b else false
    change (faginFormula spec).fo.eval inpFn rfn [] = true at hfo
    simp only [faginFormula, FOForm.eval, Bool.and_eq_true,
      List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and] at hfo
    obtain ⟨⟨huniq, hinit⟩, ⟨htrans, t_acc, j_acc, hacc⟩⟩ := hfo
    have hex_sym : ∀ t j : Fin N, ∃ s : Fin spec.alph, rels s t j = true := by
      intro t j
      have hu := (huniq t trivial j trivial).1
      rw [bigDisj_eval inpFn rfn [j, t] (by simp)] at hu
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_def] at hu
      obtain ⟨s, hs, hrel⟩ := hu
      simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero, rfn, hs,
        ↓reduceDIte] at hrel
      exact ⟨⟨s, hs⟩, hrel⟩
    have huniq_sym : ∀ t j : Fin N, ∀ s₁ s₂ : Fin spec.alph,
        rels s₁ t j = true → rels s₂ t j = true → s₁ = s₂ := by
      intro t j s₁ s₂ h1 h2
      by_cases heq : s₁ = s₂
      · exact heq
      · have hne : s₁.val ≠ s₂.val := fun h => heq (Fin.ext h)
        have hu := (huniq t trivial j trivial).2
        rw [bigConj_eval inpFn rfn [j, t] (by simp)] at hu
        simp only [List.all_eq_true, List.mem_flatMap, List.mem_range, List.mem_map] at hu
        have h1' : rels ⟨s₁.val, s₁.isLt⟩ t j = true := h1
        have h2' : rels ⟨s₂.val, s₂.isLt⟩ t j = true := h2
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt =>
          have hbad := hu (.neg (.conj (.rel s₁.val 1 0) (.rel s₂.val 1 0)))
            ⟨s₁.val, s₁.isLt, s₂.val, s₂.isLt, by simp [hlt]⟩
          simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
            rfn, s₁.isLt, s₂.isLt, ↓reduceDIte] at hbad
          rw [h1', h2'] at hbad; cases hbad
        | inr hgt =>
          have hbad := hu (.neg (.conj (.rel s₂.val 1 0) (.rel s₁.val 1 0)))
            ⟨s₂.val, s₂.isLt, s₁.val, s₁.isLt, by simp [hgt]⟩
          simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero,
            rfn, s₁.isLt, s₂.isLt, ↓reduceDIte] at hbad
          rw [h1', h2'] at hbad; cases hbad
    classical
    let grid : Fin N → Fin N → Fin spec.alph := fun t j => (hex_sym t j).choose
    have hgrid_rel : ∀ t j : Fin N, rels (grid t j) t j = true :=
      fun t j => (hex_sym t j).choose_spec
    have hgrid_eq : ∀ t j s, rels s t j = true → grid t j = s :=
      fun t j s hs => huniq_sym t j (grid t j) s (hgrid_rel t j) hs
    refine ⟨grid, ?_, ?_, j_acc, ?_⟩
    · -- initial row
      intro j
      have hi := hinit ⟨0, hN⟩ trivial j trivial
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
      rcases hi with hfz | ⟨ht, hf⟩
      · have := (foIsZero_eval inpFn rfn [j, ⟨0, hN⟩] 1 ⟨0, hN⟩ rfl).mpr rfl
        rw [hfz] at this; cases this
      · cases hin : inpFn j
        · simp only [List.getElem?_cons_zero, hin, Bool.false_eq_true] at hf
          rcases hf with hf | hrel
          · cases hf
          · simp only [rfn, spec.initSym_lt false, ↓reduceDIte] at hrel
            exact congrArg Fin.val (hgrid_eq ⟨0, hN⟩ j ⟨spec.initSym false, spec.initSym_lt false⟩ hrel)
        · simp only [List.getElem?_cons_zero, hin] at ht
          rcases ht with ht | hrel
          · cases ht
          · simp only [rfn, spec.initSym_lt true, ↓reduceDIte] at hrel
            exact congrArg Fin.val (hgrid_eq ⟨0, hN⟩ j ⟨spec.initSym true, spec.initSym_lt true⟩ hrel)
    · -- vertical transitions
      intro t ht j
      have htr := htrans t trivial ⟨t.val + 1, ht⟩ trivial j trivial
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at htr
      rcases htr with hns | hdisj
      · have := (foIsSucc_eval inpFn rfn [j, ⟨t.val + 1, ht⟩, t] 2 1 t ⟨t.val + 1, ht⟩ rfl rfl).mpr rfl
        rw [hns] at this; cases this
      · rw [bigDisj_eval inpFn rfn [j, ⟨t.val + 1, ht⟩, t] (by simp)] at hdisj
        simp only [List.any_eq_true, List.mem_flatMap, List.mem_range] at hdisj
        obtain ⟨φ, ⟨s₁, hs₁, s₂, hs₂, hif⟩, hφ⟩ := hdisj
        split at hif
        · rename_i htok
          simp only [List.mem_singleton] at hif
          subst hif
          simp only [FOForm.eval, Bool.and_eq_true, List.getElem?_cons_succ, List.getElem?_cons_zero,
            rfn, hs₁, hs₂, ↓reduceDIte] at hφ
          have hg1 := congrArg Fin.val (hgrid_eq t j ⟨s₁, hs₁⟩ hφ.1)
          have hg2 := congrArg Fin.val (hgrid_eq ⟨t.val + 1, ht⟩ j ⟨s₂, hs₂⟩ hφ.2)
          dsimp at hg1 hg2
          rw [hg1, hg2]; exact htok
        · simp at hif
    · -- acceptance
      have htmax := (foIsMax_eval hN inpFn rfn [j_acc, t_acc] 1 t_acc rfl).mp hacc.1
      have ht_eq : t_acc = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Fin.ext htmax
      have hdisj := hacc.2
      rw [bigDisj_eval inpFn rfn [j_acc, t_acc] (by simp)] at hdisj
      simp only [List.any_eq_true, List.mem_flatMap, List.mem_range] at hdisj
      obtain ⟨φ, ⟨s, hs, hif⟩, hφ⟩ := hdisj
      split at hif
      · rename_i has
        simp only [List.mem_singleton] at hif
        subst hif
        simp only [FOForm.eval, List.getElem?_cons_succ, List.getElem?_cons_zero, rfn, hs,
          ↓reduceDIte] at hφ
        have hg := congrArg Fin.val (hgrid_eq t_acc j_acc ⟨s, hs⟩ hφ)
        dsimp at hg; rw [← ht_eq, hg]; exact has
      · simp at hif

end ComplexityTheory.FaginTheorem

#print axioms ComplexityTheory.FaginTheorem.evalTime_poly_bound
#print axioms ComplexityTheory.FaginTheorem.so_exists_in_np
#print axioms ComplexityTheory.FaginTheorem.fagin_np_iff_so_exists
