/-!
# TQBF is PSPACE-Complete & Tree Evaluation Space Recursion

Authors of the original theorems:
  - Larry J. Stockmeyer and Albert R. Meyer (1973),
    "Word Problems Requiring Exponential Time"
  - Walter J. Savitch (1970), "Relationships between Nondeterministic and
    Deterministic Tape Complexities"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
We formalize both directions of the PSPACE-completeness of True Quantified
Boolean Formulas (TQBF):

1. **QBF Syntax, Semantics & Space-Bounded Tree Evaluation (`TQBF ∈ PSPACE`)**:
   We define quantified Boolean formulas (`QBF`), their recursive evaluation
   (`evalQBF`), formula size (`QBF.size`), and recursive stack-space complexity
   (`QBF.evalSpace`), proving `evalSpace_le_size` (linear space in formula size).

2. **Stockmeyer–Meyer Universal-Quantifier Reuse (`TQBF` is `PSPACE`-Hard)**:
   Given any transition relation on $n$-bit configurations (`Fin n → Bool`)
   encoded by a QBF template `stepF` of size $S$, we construct the recursive
   reachability formula `reachQBF stepF n k uBase vBase` encoding reachability
   in at most $2^k$ steps. By using universal quantification to share a single
   recursive subformula for both halves $(u, w)$ and $(w, v)$, the formula size
   grows **linearly in $k$** (`reachQBF_size_linear`) rather than exponentially
   ($2^k$), while preserving exact reachability (`reachQBF_sound_complete`).
-/

namespace ComplexityTheory.TQBFPSpace

/-! ## Section 1: Quantified Boolean Formulas (QBF) & Tree Evaluation Space -/

/-- Quantified Boolean formulas with Boolean variables indexed by `Nat`. -/
inductive QBF where
  | const (b : Bool)
  | var (v : Nat)
  | not (φ : QBF)
  | and (φ ψ : QBF)
  | or (φ ψ : QBF)
  | forallQ (v : Nat) (φ : QBF)
  | existsQ (v : Nat) (φ : QBF)
  deriving Repr

/-- Update an environment at a single variable. -/
def updateEnv (env : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun x => if x == v then b else env x

/-- Recursive DFS evaluation of a QBF (models the standard PSPACE algorithm). -/
def evalQBF (env : Nat → Bool) : QBF → Bool
  | .const b => b
  | .var v => env v
  | .not φ => !(evalQBF env φ)
  | .and φ ψ => evalQBF env φ && evalQBF env ψ
  | .or φ ψ => evalQBF env φ || evalQBF env ψ
  | .forallQ v φ =>
      evalQBF (updateEnv env v false) φ && evalQBF (updateEnv env v true) φ
  | .existsQ v φ =>
      evalQBF (updateEnv env v false) φ || evalQBF (updateEnv env v true) φ

/-- Syntactic size (number of AST nodes) of a QBF. -/
def QBF.size : QBF → Nat
  | .const _ => 1
  | .var _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .forallQ _ φ => φ.size + 1
  | .existsQ _ φ => φ.size + 1

/-- Recursive stack space (tree evaluation height) required by `evalQBF`.
    At `and`/`or`/`forallQ`/`existsQ`, the two branches reuse the same stack
    sequentially, so space takes `max` rather than `+`. -/
def QBF.evalSpace : QBF → Nat
  | .const _ => 1
  | .var _ => 1
  | .not φ => φ.evalSpace + 1
  | .and φ ψ => max φ.evalSpace ψ.evalSpace + 1
  | .or φ ψ => max φ.evalSpace ψ.evalSpace + 1
  | .forallQ _ φ => φ.evalSpace + 1
  | .existsQ _ φ => φ.evalSpace + 1

/-- **TQBF ∈ PSPACE (Tree Evaluation Space Bound)**:
    Recursive evaluation of any QBF `φ` uses stack space at most `φ.size`. -/
theorem evalSpace_le_size (φ : QBF) : φ.evalSpace ≤ φ.size := by
  induction φ with
  | const _ => simp [QBF.evalSpace, QBF.size]
  | var _ => simp [QBF.evalSpace, QBF.size]
  | not φ ih => simp [QBF.evalSpace, QBF.size]; omega
  | and φ ψ ih₁ ih₂ => simp [QBF.evalSpace, QBF.size]; omega
  | or φ ψ ih₁ ih₂ => simp [QBF.evalSpace, QBF.size]; omega
  | forallQ _ φ ih => simp [QBF.evalSpace, QBF.size]; omega
  | existsQ _ φ ih => simp [QBF.evalSpace, QBF.size]; omega

/-- Derived implication and biconditional connectives. -/
def impQ (φ ψ : QBF) : QBF := .or (.not φ) ψ
def iffQ (φ ψ : QBF) : QBF := .and (impQ φ ψ) (impQ ψ φ)

theorem evalQBF_impQ (env : Nat → Bool) (φ ψ : QBF) :
    evalQBF env (impQ φ ψ) = true ↔ (evalQBF env φ = true → evalQBF env ψ = true) := by
  simp [impQ, evalQBF]
  cases evalQBF env φ <;> cases evalQBF env ψ <;> simp

theorem evalQBF_iffQ (env : Nat → Bool) (φ ψ : QBF) :
    evalQBF env (iffQ φ ψ) = true ↔ (evalQBF env φ = evalQBF env ψ) := by
  simp [iffQ, impQ, evalQBF]
  cases evalQBF env φ <;> cases evalQBF env ψ <;> simp

/-! ## Section 2: Bit-Vector Configurations & Block Quantification -/

/-- An `n`-bit machine configuration. -/
abbrev Config (n : Nat) := Fin n → Bool

/-- Read an `n`-bit configuration from `env` starting at variable offset `base`. -/
def readBits (env : Nat → Bool) (base n : Nat) : Config n :=
  fun i => env (base + i.val)

/-- Overwrite variables `[base, base + n)` in `env` with configuration `cfg`. -/
def writeBits (env : Nat → Bool) (base n : Nat) (cfg : Config n) : Nat → Bool :=
  fun x =>
    if h : base ≤ x ∧ x < base + n then cfg ⟨x - base, by omega⟩ else env x

theorem readBits_writeBits_self (env : Nat → Bool) (base n : Nat) (cfg : Config n) :
    readBits (writeBits env base n cfg) base n = cfg := by
  funext i
  unfold readBits writeBits
  have h : base ≤ base + i.val ∧ base + i.val < base + n := ⟨Nat.le_add_right _ _, by omega⟩
  simp [h]

theorem readBits_writeBits_disjoint (env : Nat → Bool) (base₁ base₂ n : Nat) (cfg : Config n)
    (hdisj : base₁ + n ≤ base₂ ∨ base₂ + n ≤ base₁) :
    readBits (writeBits env base₁ n cfg) base₂ n = readBits env base₂ n := by
  funext i
  unfold readBits writeBits
  have hnot : ¬ (base₁ ≤ base₂ + i.val ∧ base₂ + i.val < base₁ + n) := by omega
  simp [hnot]

/-- Formula asserting that bit-blocks `[uBase, uBase + n)` and `[vBase, vBase + n)` are equal. -/
def eqVec (uBase vBase : Nat) : Nat → QBF
  | 0 => .const true
  | m + 1 => .and (eqVec uBase vBase m) (iffQ (.var (uBase + m)) (.var (vBase + m)))

theorem eqVec_size (uBase vBase n : Nat) :
    (eqVec uBase vBase n).size = 1 + 10 * n := by
  induction n with
  | zero => simp [eqVec, QBF.size]
  | succ m ih =>
    simp [eqVec, iffQ, impQ, QBF.size, ih]
    omega

theorem evalQBF_eqVec (env : Nat → Bool) (uBase vBase n : Nat) :
    evalQBF env (eqVec uBase vBase n) = true ↔
      readBits env uBase n = readBits env vBase n := by
  induction n with
  | zero =>
    simp [eqVec, evalQBF]
    funext i; exact Fin.elim0 i
  | succ m ih =>
    simp only [eqVec, evalQBF, Bool.and_eq_true, evalQBF_iffQ, ih]
    constructor
    · rintro ⟨hprev, hlast⟩
      funext i
      by_cases hi : i.val < m
      · exact congrFun hprev ⟨i.val, hi⟩
      · have hEq : i.val = m := by omega
        simpa [readBits, hEq] using hlast
    · intro heq
      refine ⟨?_, ?_⟩
      · funext i
        exact congrFun heq ⟨i.val, by omega⟩
      · exact congrFun heq ⟨m, Nat.lt_succ_self m⟩

/-- Universally quantify over the `n`-bit block `[base, base + n)`. -/
def forallVec (base : Nat) : Nat → QBF → QBF
  | 0, φ => φ
  | m + 1, φ => forallVec base m (.forallQ (base + m) φ)

/-- Existentially quantify over the `n`-bit block `[base, base + n)`. -/
def existsVec (base : Nat) : Nat → QBF → QBF
  | 0, φ => φ
  | m + 1, φ => existsVec base m (.existsQ (base + m) φ)

theorem forallVec_size (base n : Nat) (φ : QBF) :
    (forallVec base n φ).size = φ.size + n := by
  induction n generalizing φ with
  | zero => simp [forallVec]
  | succ m ih => simp [forallVec, ih, QBF.size]; omega

theorem existsVec_size (base n : Nat) (φ : QBF) :
    (existsVec base n φ).size = φ.size + n := by
  induction n generalizing φ with
  | zero => simp [existsVec]
  | succ m ih => simp [existsVec, ih, QBF.size]; omega

private theorem updateEnv_writeBits (env : Nat → Bool) (base m : Nat)
    (cfg : Config (m + 1)) :
    updateEnv (writeBits env base m (fun i => cfg ⟨i.val, by omega⟩)) (base + m) (cfg ⟨m, Nat.lt_succ_self m⟩) =
      writeBits env base (m + 1) cfg := by
  funext x
  unfold updateEnv writeBits
  by_cases hxm : x = base + m
  · subst hxm
    simp
  · have hbeq : (x == base + m) = false := beq_false_of_ne hxm
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : base ≤ x ∧ x < base + m
    · have hlt' : base ≤ x ∧ x < base + (m + 1) := ⟨hlt.1, by omega⟩
      simp [hlt, hlt']
    · have hlt' : ¬ (base ≤ x ∧ x < base + (m + 1)) := by omega
      simp [hlt, hlt']

private theorem writeBits_zero (env : Nat → Bool) (base : Nat) (cfg : Config 0) :
    writeBits env base 0 cfg = env := by
  funext x
  unfold writeBits
  split
  · omega
  · rfl

theorem evalQBF_forallVec (env : Nat → Bool) (base n : Nat) (φ : QBF) :
    evalQBF env (forallVec base n φ) = true ↔
      ∀ cfg : Config n, evalQBF (writeBits env base n cfg) φ = true := by
  induction n generalizing φ with
  | zero =>
    simp only [forallVec]
    constructor
    · intro h cfg
      rw [writeBits_zero]; exact h
    · intro h
      simpa [writeBits_zero] using h Fin.elim0
  | succ m ih =>
    simp only [forallVec]
    rw [ih (.forallQ (base + m) φ)]
    constructor
    · intro h cfg
      have hsub := h (fun i => cfg ⟨i.val, by omega⟩)
      simp only [evalQBF, Bool.and_eq_true] at hsub
      rw [← updateEnv_writeBits env base m cfg]
      cases hbit : cfg ⟨m, Nat.lt_succ_self m⟩
      · exact hsub.1
      · exact hsub.2
    · intro h cfg₀
      simp only [evalQBF, Bool.and_eq_true]
      constructor
      · let cfgF : Config (m + 1) := fun i =>
          if hi : i.val < m then cfg₀ ⟨i.val, hi⟩ else false
        have hspec := h cfgF
        rw [← updateEnv_writeBits env base m cfgF] at hspec
        have h1 : (fun i : Fin m => cfgF ⟨i.val, by omega⟩) = cfg₀ := by
          funext i; simp [cfgF, i.isLt]
        have h2 : cfgF ⟨m, Nat.lt_succ_self m⟩ = false := by simp [cfgF]
        simpa [h1, h2] using hspec
      · let cfgT : Config (m + 1) := fun i =>
          if hi : i.val < m then cfg₀ ⟨i.val, hi⟩ else true
        have hspec := h cfgT
        rw [← updateEnv_writeBits env base m cfgT] at hspec
        have h1 : (fun i : Fin m => cfgT ⟨i.val, by omega⟩) = cfg₀ := by
          funext i; simp [cfgT, i.isLt]
        have h2 : cfgT ⟨m, Nat.lt_succ_self m⟩ = true := by simp [cfgT]
        simpa [h1, h2] using hspec

theorem evalQBF_existsVec (env : Nat → Bool) (base n : Nat) (φ : QBF) :
    evalQBF env (existsVec base n φ) = true ↔
      ∃ cfg : Config n, evalQBF (writeBits env base n cfg) φ = true := by
  induction n generalizing φ with
  | zero =>
    simp only [existsVec]
    constructor
    · intro h
      exact ⟨Fin.elim0, by rw [writeBits_zero]; exact h⟩
    · rintro ⟨cfg, h⟩
      rw [writeBits_zero] at h; exact h
  | succ m ih =>
    simp only [existsVec]
    rw [ih (.existsQ (base + m) φ)]
    constructor
    · rintro ⟨cfg₀, h⟩
      simp only [evalQBF, Bool.or_eq_true] at h
      rcases h with hF | hT
      · let cfgF : Config (m + 1) := fun i =>
          if hi : i.val < m then cfg₀ ⟨i.val, hi⟩ else false
        refine ⟨cfgF, ?_⟩
        rw [← updateEnv_writeBits env base m cfgF]
        have h1 : (fun i : Fin m => cfgF ⟨i.val, by omega⟩) = cfg₀ := by
          funext i; simp [cfgF, i.isLt]
        have h2 : cfgF ⟨m, Nat.lt_succ_self m⟩ = false := by simp [cfgF]
        simpa [h1, h2] using hF
      · let cfgT : Config (m + 1) := fun i =>
          if hi : i.val < m then cfg₀ ⟨i.val, hi⟩ else true
        refine ⟨cfgT, ?_⟩
        rw [← updateEnv_writeBits env base m cfgT]
        have h1 : (fun i : Fin m => cfgT ⟨i.val, by omega⟩) = cfg₀ := by
          funext i; simp [cfgT, i.isLt]
        have h2 : cfgT ⟨m, Nat.lt_succ_self m⟩ = true := by simp [cfgT]
        simpa [h1, h2] using hT
    · rintro ⟨cfg, h⟩
      refine ⟨fun i => cfg ⟨i.val, by omega⟩, ?_⟩
      simp only [evalQBF, Bool.or_eq_true]
      rw [← updateEnv_writeBits env base m cfg] at h
      cases hbit : cfg ⟨m, Nat.lt_succ_self m⟩
      · left; simpa [hbit] using h
      · right; simpa [hbit] using h

/-! ## Section 3: Stockmeyer–Meyer Universal-Quantifier Reachability Reduction -/

/-- Reachability in at most `2^k` steps in a configuration graph `step`. -/
def ReachPow {n : Nat} (step : Config n → Config n → Bool) : Nat → Config n → Config n → Prop
  | 0, u, v => u = v ∨ step u v = true
  | k + 1, u, v => ∃ w : Config n, ReachPow step k u w ∧ ReachPow step k w v

/-- A single-step QBF encoding for `step`: given variable block offsets `uBase` and `vBase`
    (disjoint), `stepF uBase vBase` evaluates to `step (readBits env uBase n) (readBits env vBase n)`
    and has size bounded by `stepSize`. -/
structure StepQBF (n : Nat) (step : Config n → Config n → Bool) where
  stepF : Nat → Nat → QBF
  stepSize : Nat
  size_le : ∀ uBase vBase, (stepF uBase vBase).size ≤ stepSize
  correct : ∀ env uBase vBase,
    evalQBF env (stepF uBase vBase) = step (readBits env uBase n) (readBits env vBase n)

/-- **Stockmeyer–Meyer Reachability QBF (`reachQBF`)**:
    Allocates fresh variable blocks starting at `freshBase` (assuming `uBase + n ≤ freshBase`
    and `vBase + n ≤ freshBase`) and uses universal quantification over `(a, b)` so that
    `reachQBF` recurses **only once** at level `k`. -/
def reachQBF {n : Nat} {step : Config n → Config n → Bool}
    (enc : StepQBF n step) : Nat → Nat → Nat → Nat → QBF
  | 0, uBase, vBase, _ =>
      .or (eqVec uBase vBase n) (enc.stepF uBase vBase)
  | k + 1, uBase, vBase, freshBase =>
      let wBase := freshBase
      let aBase := freshBase + n
      let bBase := freshBase + 2 * n
      let nextFresh := freshBase + 3 * n
      let guard := .or
        (.and (eqVec aBase uBase n) (eqVec bBase wBase n))
        (.and (eqVec aBase wBase n) (eqVec bBase vBase n))
      let sub := reachQBF enc k aBase bBase nextFresh
      existsVec wBase n (forallVec aBase n (forallVec bBase n (impQ guard sub)))

/-- **Linear-in-`k` Formula Size Bound**:
    Because `reachQBF` calls itself only once per level via universal-quantifier reuse,
    its size is `O(k · n + stepSize)` — polynomial in `n` even for `k = n` ($2^n$ steps)! -/
theorem reachQBF_size_linear {n : Nat} {step : Config n → Config n → Bool}
    (enc : StepQBF n step) (k uBase vBase freshBase : Nat) :
    (reachQBF enc k uBase vBase freshBase).size ≤
      (10 * n + enc.stepSize + 2) + k * (43 * n + 9) := by
  induction k generalizing uBase vBase freshBase with
  | zero =>
    simp only [reachQBF, QBF.size, eqVec_size, Nat.zero_mul, Nat.add_zero]
    have hs := enc.size_le uBase vBase
    omega
  | succ k ih =>
    simp only [reachQBF, existsVec_size, forallVec_size, impQ, QBF.size, eqVec_size]
    have hsub := ih (freshBase + n) (freshBase + 2 * n) (freshBase + 3 * n)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **Exact Soundness and Completeness of `reachQBF`**:
    Whenever `uBase` and `vBase` lie strictly below `freshBase` (i.e., `uBase + n ≤ freshBase`
    and `vBase + n ≤ freshBase`), `reachQBF enc k uBase vBase freshBase` evaluates to `true`
    iff `ReachPow step k (readBits env uBase n) (readBits env vBase n)`. -/
theorem reachQBF_sound_complete {n : Nat} {step : Config n → Config n → Bool}
    (enc : StepQBF n step) (k uBase vBase freshBase : Nat) (env : Nat → Bool)
    (hu : uBase + n ≤ freshBase) (hv : vBase + n ≤ freshBase) :
    evalQBF env (reachQBF enc k uBase vBase freshBase) = true ↔
      ReachPow step k (readBits env uBase n) (readBits env vBase n) := by
  induction k generalizing uBase vBase freshBase env with
  | zero =>
    simp only [reachQBF, evalQBF, Bool.or_eq_true, evalQBF_eqVec, enc.correct, ReachPow]
  | succ k ih =>
    simp only [reachQBF, ReachPow]
    rw [evalQBF_existsVec]
    constructor
    · rintro ⟨w, hforall⟩
      refine ⟨w, ?_, ?_⟩
      · -- Instantiate a = u, b = w
        rw [evalQBF_forallVec] at hforall
        have h1 := hforall (readBits env uBase n)
        rw [evalQBF_forallVec] at h1
        have h2 := h1 w
        rw [evalQBF_impQ] at h2
        let env' := writeBits (writeBits (writeBits env freshBase n w)
          (freshBase + n) n (readBits env uBase n)) (freshBase + 2 * n) n w
        have ha_eq : readBits env' (freshBase + n) n = readBits env uBase n := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_self]
        have hb_eq : readBits env' (freshBase + 2 * n) n = w := by
          dsimp [env']
          rw [readBits_writeBits_self]
        have hu_eq : readBits env' uBase n = readBits env uBase n := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        have hw_eq : readBits env' freshBase n = w := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_self]
        have hguard : evalQBF env' (.or
            (.and (eqVec (freshBase + n) uBase n) (eqVec (freshBase + 2 * n) freshBase n))
            (.and (eqVec (freshBase + n) freshBase n) (eqVec (freshBase + 2 * n) vBase n))) = true := by
          simp only [evalQBF, Bool.or_eq_true, Bool.and_eq_true, evalQBF_eqVec]
          left
          exact ⟨by rw [ha_eq, hu_eq], by rw [hb_eq, hw_eq]⟩
        have hsub := h2 hguard
        have hreach := (ih (freshBase + n) (freshBase + 2 * n) (freshBase + 3 * n) env'
          (by omega) (by omega)).mp hsub
        rwa [ha_eq, hb_eq] at hreach
      · -- Instantiate a = w, b = v
        rw [evalQBF_forallVec] at hforall
        have h1 := hforall w
        rw [evalQBF_forallVec] at h1
        have h2 := h1 (readBits env vBase n)
        rw [evalQBF_impQ] at h2
        let env' := writeBits (writeBits (writeBits env freshBase n w)
          (freshBase + n) n w) (freshBase + 2 * n) n (readBits env vBase n)
        have ha_eq : readBits env' (freshBase + n) n = w := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_self]
        have hb_eq : readBits env' (freshBase + 2 * n) n = readBits env vBase n := by
          dsimp [env']
          rw [readBits_writeBits_self]
        have hv_eq : readBits env' vBase n = readBits env vBase n := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        have hw_eq : readBits env' freshBase n = w := by
          dsimp [env']
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
          rw [readBits_writeBits_self]
        have hguard : evalQBF env' (.or
            (.and (eqVec (freshBase + n) uBase n) (eqVec (freshBase + 2 * n) freshBase n))
            (.and (eqVec (freshBase + n) freshBase n) (eqVec (freshBase + 2 * n) vBase n))) = true := by
          simp only [evalQBF, Bool.or_eq_true, Bool.and_eq_true, evalQBF_eqVec]
          right
          exact ⟨by rw [ha_eq, hw_eq], by rw [hb_eq, hv_eq]⟩
        have hsub := h2 hguard
        have hreach := (ih (freshBase + n) (freshBase + 2 * n) (freshBase + 3 * n) env'
          (by omega) (by omega)).mp hsub
        rwa [ha_eq, hb_eq] at hreach
    · rintro ⟨w, hleft, hright⟩
      refine ⟨w, ?_⟩
      rw [evalQBF_forallVec]
      intro a
      rw [evalQBF_forallVec]
      intro b
      rw [evalQBF_impQ]
      intro hguard
      let env' := writeBits (writeBits (writeBits env freshBase n w)
        (freshBase + n) n a) (freshBase + 2 * n) n b
      have ha_eq : readBits env' (freshBase + n) n = a := by
        dsimp [env']
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_self]
      have hb_eq : readBits env' (freshBase + 2 * n) n = b := by
        dsimp [env']
        rw [readBits_writeBits_self]
      have hu_eq : readBits env' uBase n = readBits env uBase n := by
        dsimp [env']
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
      have hv_eq : readBits env' vBase n = readBits env vBase n := by
        dsimp [env']
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
      have hw_eq : readBits env' freshBase n = w := by
        dsimp [env']
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
        rw [readBits_writeBits_self]
      simp only [evalQBF, Bool.or_eq_true, Bool.and_eq_true, evalQBF_eqVec] at hguard
      rw [ih (freshBase + n) (freshBase + 2 * n) (freshBase + 3 * n) env' (by omega) (by omega)]
      rw [ha_eq, hb_eq]
      rcases hguard with ⟨hau, hbw⟩ | ⟨haw, hbv⟩
      · rw [ha_eq, hu_eq] at hau
        rw [hb_eq, hw_eq] at hbw
        rw [hau, hbw]
        exact hleft
      · rw [ha_eq, hw_eq] at haw
        rw [hb_eq, hv_eq] at hbv
        rw [haw, hbv]
        exact hright

/-- **TQBF is PSPACE-Hard (Closed Formula for Start-to-Accept Reachability)**:
    Given fixed `start` and `target` configurations in `{0, 1}^n`, setting `u = start`
    and `v = target` yields a closed QBF of size `O(n^2 + stepSize)` that evaluates to
    `true` iff `target` is reachable from `start` in at most `2^n` steps. -/
def closedReachQBF {n : Nat} {step : Config n → Config n → Bool}
    (enc : StepQBF n step) (k : Nat) (start target : Config n) : QBF :=
  let fixStart : QBF := (List.finRange n).foldl
    (fun acc i => .and acc (iffQ (.var i.val) (.const (start i)))) (.const true)
  let fixTarget : QBF := (List.finRange n).foldl
    (fun acc i => .and acc (iffQ (.var (n + i.val)) (.const (target i)))) (.const true)
  existsVec 0 n (existsVec n n (.and (.and fixStart fixTarget) (reachQBF enc k 0 n (2 * n))))

private theorem evalQBF_fixConfig (env : Nat → Bool) (base n : Nat) (cfg : Config n) :
    evalQBF env ((List.finRange n).foldl
      (fun acc i => .and acc (iffQ (.var (base + i.val)) (.const (cfg i)))) (.const true)) = true ↔
      readBits env base n = cfg := by
  have hfold : ∀ (ls : List (Fin n)) (init : QBF),
      evalQBF env (ls.foldl (fun acc i => .and acc (iffQ (.var (base + i.val)) (.const (cfg i)))) init) = true ↔
        evalQBF env init = true ∧ ∀ i ∈ ls, env (base + i.val) = cfg i := by
    intro ls
    induction ls with
    | nil =>
      intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, ih, evalQBF, Bool.and_eq_true, evalQBF_iffQ, List.mem_cons]
      constructor
      · rintro ⟨⟨hi, hx⟩, hxs⟩
        refine ⟨hi, fun y hy => ?_⟩
        rcases hy with rfl | hmem
        · exact hx
        · exact hxs y hmem
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩
  rw [hfold]
  simp only [evalQBF, true_and]
  constructor
  · intro h; funext i; exact h i (List.mem_finRange i)
  · intro h i _; exact congrFun h i

theorem tqbf_pspace_hard {n : Nat} {step : Config n → Config n → Bool}
    (enc : StepQBF n step) (k : Nat) (start target : Config n) :
    evalQBF (fun _ => false) (closedReachQBF enc k start target) = true ↔
      ReachPow step k start target := by
  unfold closedReachQBF
  rw [evalQBF_existsVec]
  constructor
  · rintro ⟨u, hu⟩
    rw [evalQBF_existsVec] at hu
    rcases hu with ⟨v, hv⟩
    simp only [evalQBF, Bool.and_eq_true] at hv
    rcases hv with ⟨⟨hfs, hft⟩, hreach⟩
    let env' := writeBits (writeBits (fun _ => false) 0 n u) n n v
    have hsu : readBits env' 0 n = start := by
      have := (evalQBF_fixConfig env' 0 n start).mp (by simpa [env'] using hfs)
      exact this
    have htv : readBits env' n n = target := by
      have := (evalQBF_fixConfig env' n n target).mp hft
      exact this
    have hr := (reachQBF_sound_complete enc k 0 n (2 * n) env' (by omega) (by omega)).mp hreach
    rwa [hsu, htv] at hr
  · intro hreach
    refine ⟨start, ?_⟩
    rw [evalQBF_existsVec]
    refine ⟨target, ?_⟩
    let env' := writeBits (writeBits (fun _ => false) 0 n start) n n target
    have hsu : readBits env' 0 n = start := by
      dsimp [env']
      rw [readBits_writeBits_disjoint _ _ _ _ _ (Or.inr (by omega))]
      rw [readBits_writeBits_self]
    have htv : readBits env' n n = target := by
      dsimp [env']
      rw [readBits_writeBits_self]
    simp only [evalQBF, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := (evalQBF_fixConfig env' 0 n start).mpr hsu
      simpa [env'] using this
    · exact (evalQBF_fixConfig env' n n target).mpr htv
    · rw [reachQBF_sound_complete enc k 0 n (2 * n) env' (by omega) (by omega), hsu, htv]
      exact hreach

end ComplexityTheory.TQBFPSpace

#print axioms ComplexityTheory.TQBFPSpace.evalSpace_le_size
#print axioms ComplexityTheory.TQBFPSpace.reachQBF_size_linear
#print axioms ComplexityTheory.TQBFPSpace.reachQBF_sound_complete
#print axioms ComplexityTheory.TQBFPSpace.tqbf_pspace_hard
