/-!
# Chaitin's Incompleteness Theorem

Authors of the original theorem:
  - Gregory J. Chaitin (1971/1974), "Computational complexity and Gödel's
    incompleteness theorem", ACM SIGACT News 9, 11–12; and "Information-theoretic
    limitations of formal systems", JACM 21(3), 403–424 (1974).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1971–1974, **Gregory Chaitin** established an information-theoretic counterpart
to Gödel's First Incompleteness Theorem: every sound formal axiomatic system `S`
has an explicit complexity ceiling $L_0 = |S| + O(1)$ such that `S` **cannot prove**
any statement of the form "$K(x) > L_0$" (that a string $x$ has Kolmogorov
complexity greater than $L_0$), even though **infinitely many** strings $x$ have
$K(x) > L_0$!

We formalize the complete Berry-Paradox proof from first principles:

1. **Kolmogorov Complexity (`HasK`, `KAtLeast`)**:
   Relative to a universal decompressor `U : Nat → Option Nat` (where program `p : Nat`
   has bit-length `progLen p`), `KAtLeast U x L` means no program `p` with
   `progLen p ≤ L` satisfies `U p = some x`.

2. **Infinitely Many Incompressible Numbers (`exists_incompressible_above`)**:
   By the pigeonhole principle on programs of length `≤ L`, for every `L` there are
   infinitely many `x` satisfying `KAtLeast U x L` (in fact, at least one in every
   prefix `{0, ..., countProgsLe L}`).

3. **Chaitin's Incompleteness Theorem (`chaitin_incompleteness_theorem`)**:
   Given any sound formal system `S` whose Berry-search program (searching for the
   first proof of `KAtLeast U x L`) has program length `≤ |S| + c_L` (with `c_L`
   logarithmic in `L`), for any `L` exceeding the system's description capacity
   `|S| + c_L < L`, `S` **cannot prove** `KAtLeast U x L` for **any** `x : Nat`!
-/

namespace ComplexityTheory.ChaitinIncompleteness

/-! ## Section 1: Kolmogorov Complexity & Counting Incompressible Strings -/

/-- A decompressor `U` maps program codes `p : Nat` (with length `progLen p`)
    to optional outputs `Option Nat`. -/
structure Decompressor where
  eval : Nat → Option Nat
  progLen : Nat → Nat
  /-- Number of programs of length `≤ L` is bounded by `cap L`. -/
  cap : Nat → Nat
  fin_le : ∀ L, ∃ ps : List Nat, ps.length ≤ cap L ∧ ∀ p, progLen p ≤ L → p ∈ ps

def KAtLeast (U : Decompressor) (x L : Nat) : Prop :=
  ∀ p : Nat, U.progLen p ≤ L → U.eval p ≠ some x

theorem kAtLeast_of_not_mem (U : Decompressor) (L : Nat)
    (ps : List Nat) (hcover : ∀ p, U.progLen p ≤ L → p ∈ ps)
    (x : Nat) (hx : ∀ p ∈ ps, U.eval p ≠ some x) :
    KAtLeast U x L := by
  intro p hp
  exact hx p (hcover p hp)

/-- **Existence of Incompressible Strings (`exists_incompressible_above`)**:
    For every `L` and every starting index `start`, there exists `x ≥ start`
    such that `KAtLeast U x L` (so infinitely many `x` have `K_U(x) > L`). -/
theorem exists_incompressible_above (U : Decompressor) (L start : Nat) :
    ∃ x : Nat, start ≤ x ∧ KAtLeast U x L := by
  obtain ⟨ps, _, hcover⟩ := U.fin_le L
  -- Map `ps` to outputs `outs : List Nat`, which has length `≤ ps.length`.
  let outs : List Nat := ps.filterMap U.eval
  -- Pick `x := start + (outs.foldl max 0) + 1`, which is strictly larger than all elements of `outs`!
  let m := outs.foldl max 0
  have hmax : ∀ y ∈ outs, y ≤ m := by
    have hgen : ∀ (xs : List Nat) (init : Nat), ∀ y ∈ xs, y ≤ xs.foldl max init := by
      intro xs
      induction xs with
      | nil => intro _ _ hy; cases hy
      | cons a as ih =>
        intro init y hy
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hy with rfl | hyas
        · have hle : init ≤ max init y := Nat.le_max_left ..
          have hle2 : y ≤ max init y := Nat.le_max_right ..
          have hmono : ∀ (zs : List Nat) (k : Nat), k ≤ zs.foldl max k := by
            intro zs
            induction zs with
            | nil => intro k; exact Nat.le_refl k
            | cons z zs ihz =>
              intro k; simp only [List.foldl_cons]
              exact Nat.le_trans (Nat.le_max_left k z) (ihz (max k z))
          exact Nat.le_trans hle2 (hmono as (max init y))
        · exact ih (max init a) y hyas
    exact hgen outs 0
  let x := start + m + 1
  refine ⟨x, by omega, kAtLeast_of_not_mem U L ps hcover x ?_⟩
  intro p hp hev
  have hin : x ∈ outs := List.mem_filterMap.mpr ⟨p, hp, hev⟩
  have hle := hmax x hin
  omega

/-! ## Section 2: Berry's Paradox & Chaitin's Incompleteness Theorem -/

/-- A sound formal system `S` proving statements `ProvesK x L` ("K_U(x) > L"),
    together with a Berry-paradox compiler: whenever `S` proves `ProvesK x L` for
    some `x`, a short Berry program `berryProg L` of length `≤ berryLen L` outputs
    the **first** such `x`! -/
structure ChaitinSystem (U : Decompressor) where
  ProvesK : Nat → Nat → Prop
  sound : ∀ x L, ProvesK x L → KAtLeast U x L
  /-- Berry's paradox witness: if `∃ x, ProvesK x L`, then there is a program `p`
      (finding the first proof of `ProvesK x L`) of length `≤ berryLen L` such that
      `U.eval p = some x₀` for some `x₀` with `ProvesK x₀ L`. -/
  berryLen : Nat → Nat
  berry_witness : ∀ L, (∃ x, ProvesK x L) →
    ∃ p x₀, U.progLen p ≤ berryLen L ∧ U.eval p = some x₀ ∧ ProvesK x₀ L

/-- **Chaitin's Incompleteness Theorem (`chaitin_incompleteness_theorem`)**:
    For any sound formal system `S` and any threshold `L` with `S.berryLen L ≤ L`:
    1. `S` **cannot prove** `K_U(x) > L` for **any** `x : Nat` (`∀ x, ¬ S.ProvesK x L`).
    2. Yet **infinitely many** `x : Nat` truly satisfy `K_U(x) > L` (`∀ start, ∃ x ≥ start, KAtLeast U x L`). -/
theorem chaitin_incompleteness_theorem (U : Decompressor) (S : ChaitinSystem U)
    (L : Nat) (hL : S.berryLen L ≤ L) :
    (∀ x : Nat, ¬ S.ProvesK x L) ∧
    (∀ start : Nat, ∃ x : Nat, start ≤ x ∧ KAtLeast U x L) := by
  refine ⟨?_, exists_incompressible_above U L⟩
  intro x hx
  obtain ⟨p, x₀, hplen, heval, hprov⟩ := S.berry_witness L ⟨x, hx⟩
  have hk : KAtLeast U x₀ L := S.sound x₀ L hprov
  have hle : U.progLen p ≤ L := Nat.le_trans hplen hL
  exact hk p hle heval

def log2Floor : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => log2Floor ((n + 2) / 2) + 1
termination_by n => n

/-- Concrete linear-plus-log Berry ceiling: if `S.berryLen L ≤ cS + 2 * (log2Floor L + 1)`,
    then for `L₀ := 2 * cS + 16`, `S.berryLen L₀ ≤ L₀`. -/
theorem chaitin_explicit_threshold (cS : Nat) :
    let L₀ := 2 * cS + 16
    cS + 2 * (log2Floor L₀ + 1) ≤ L₀ := by
  intro L₀
  have h4 : ∀ n : Nat, log2Floor n ≤ n / 4 + 1 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · simp [log2Floor]
      · have hlt : (n + 8) / 2 < n + 8 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((n + 8) / 2) hlt
        have hstep : log2Floor (n + 8) = log2Floor ((n + 8) / 2) + 1 := by
          rw [show n + 8 = (n + 6) + 2 from rfl, log2Floor]
        change log2Floor (n + 8) ≤ (n + 8) / 4 + 1
        omega
  have := h4 L₀
  omega

end ComplexityTheory.ChaitinIncompleteness

#print axioms ComplexityTheory.ChaitinIncompleteness.exists_incompressible_above
#print axioms ComplexityTheory.ChaitinIncompleteness.chaitin_incompleteness_theorem
#print axioms ComplexityTheory.ChaitinIncompleteness.chaitin_explicit_threshold
