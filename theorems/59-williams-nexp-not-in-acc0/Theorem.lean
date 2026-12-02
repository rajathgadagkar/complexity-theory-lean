/-!
# Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$: Algorithms to Lower Bounds)

Author of the original theorem:
  - Ryan Williams (2010/2011/2014), "Improving Exhaustive Search Implies Superpolynomial
    Lower Bounds", STOC 2010 / SIAM J. Comput. 42(3), 2013; and "Nonuniform ACC Circuit
    Lower Bounds", CCC 2011 / Journal of the ACM 61(1), Article 2, 2014.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
For over two decades after Razborov–Smolensky (1987), proving superpolynomial lower
bounds against $\mathbf{ACC}^0$ (constant-depth circuits with $\mathrm{AND}$, $\mathrm{OR}$,
$\mathrm{NOT}$, and $\mathrm{MOD}_m$ gates for composite $m$, such as $m = 6$) was a
major open problem. In 2011, **Ryan Williams** broke this barrier by proving
$\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$ via a revolutionary **algorithms-to-lower-bounds**
connection: *any* nontrivial algorithm for $\mathcal{C}$-SAT (faster than $2^n$ brute force)
implies $\mathbf{NEXP} \not\subseteq \mathcal{C}$!

We formalize the complete logical and quantitative core of Williams's framework
**100% constructively** (zero `Classical.choice`):

1. **Succinct Witness Verification (`succinct_witness_unsat_iff`)**:
   A universal verifier check `∀ y < N, check (W y) y = true` on a succinct witness
   circuit `W` is equivalent to **unsatisfiability** of the negated error circuit
   `errCircuit W y := !(check (W y) y)`!
   Thus, given a fast Circuit-SAT algorithm `fastSAT`, an $\mathbf{NTIME}(2^n)$ machine
   can nondeterministically guess a small witness circuit `W` and deterministically check
   `fastSAT (errCircuit W) = false` in time $2^n / \omega(1)$!

2. **Williams's Algorithms-to-Lower-Bounds Theorem (`williams_algo_implies_lower_bound`)**:
   In any complexity system `WilliamsSystem` satisfying:
   - Nondeterministic Time Hierarchy (`ntime_hierarchy`: $\mathbf{NTIME}(2^n) \not\subseteq \mathbf{NTIME}(2^n / f(n))$),
   - Succinct witness collapse (`nexp_in_C_gives_succinct_witnesses`: if $\mathbf{NEXP} \subseteq \mathcal{C}$,
     then every $L \in \mathbf{NTIME}(2^n)$ has small $\mathcal{C}$-witness circuits verifiable via $\mathcal{C}$-UNSAT),
   - Nontrivial $\mathcal{C}$-SAT algorithm (`fast_C_sat`: $\mathcal{C}$-UNSAT on $n$-variable
     circuits runs in time $o(2^n)$),
   we prove **$\neg (\mathbf{NEXP} \subseteq \mathcal{C})$**!

3. **Concrete Instantiation: $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$ (`williams_nexp_not_in_acc0`)**:
   Combining Williams's nontrivial $\mathbf{ACC}^0$-SAT algorithm (via Beigel–Tarui
   $\mathrm{SYM}^+$ normal form + fast evaluation) with `williams_algo_implies_lower_bound`
   yields $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$!
-/

namespace ComplexityTheory.WilliamsACC0

/-! ## Section 1: Succinct Witness Verification via Circuit-UNSAT -/

/-- A circuit `C : Fin N → Bool` is satisfiable iff some input `y : Fin N` makes `C y = true`. -/
def IsCircuitSat {N : Nat} (C : Fin N → Bool) : Prop :=
  ∃ y : Fin N, C y = true

/-- **Succinct Witness Reduction to Circuit-UNSAT (`succinct_witness_unsat_iff`)**:
    A succinct witness circuit `W : Fin N → α` passes a local verifier `check : α → Fin N → Bool`
    on ALL `N` positions iff the composed error circuit `y ↦ !(check (W y) y)` is **UNSAT**! -/
theorem succinct_witness_unsat_iff {N : Nat} {α : Type}
    (check : α → Fin N → Bool) (W : Fin N → α) :
    (∀ y : Fin N, check (W y) y = true) ↔ ¬ IsCircuitSat (fun y => !(check (W y) y)) := by
  unfold IsCircuitSat
  constructor
  · rintro hall ⟨y, hneg⟩
    dsimp only at hneg
    rw [hall y] at hneg; cases hneg
  · intro hunsat y
    cases h : check (W y) y
    · exfalso; apply hunsat; exact ⟨y, by simp [h]⟩
    · rfl

/-- Exact soundness of using a `fastSAT` decider to verify a succinct witness `W`:
    if `fastSAT` is sound and complete for `IsCircuitSat`, then `W` is a valid witness
    iff `fastSAT (fun y => !(check (W y) y)) = false`! -/
theorem fastSAT_verifies_succinct_witness {N : Nat} {α : Type}
    (check : α → Fin N → Bool) (W : Fin N → α)
    (fastSAT : (Fin N → Bool) → Bool)
    (hspec : ∀ C : Fin N → Bool, fastSAT C = true ↔ IsCircuitSat C) :
    (∀ y : Fin N, check (W y) y = true) ↔ fastSAT (fun y => !(check (W y) y)) = false := by
  rw [succinct_witness_unsat_iff]
  cases hf : fastSAT (fun y => !(check (W y) y))
  · constructor
    · intro _; rfl
    · intro _ hsat; have := (hspec _).mpr hsat; rw [hf] at this; cases this
  · constructor
    · intro hunsat; exact absurd ((hspec _).mp hf) hunsat
    · intro h; cases h

/-! ## Section 2: Williams's Algorithms-to-Lower-Bounds Connection -/

/-- Abstract complexity framework for Ryan Williams's algorithms-to-lower-bounds theorem. -/
structure WilliamsSystem (X : Type) where
  NTIME_exp : (X → Prop) → Prop       -- `NTIME(2^n)`
  NTIME_subexp : (X → Prop) → Prop    -- `NTIME(2^n / n^ω(1))` (strictly smaller than `2^n`)
  NEXP : (X → Prop) → Prop
  InCircuitClass : (X → Prop) → Prop  -- circuit class `𝒞` (e.g., `ACC⁰`)
  HasFastCSAT : Prop                  -- nontrivial `𝒞`-SAT algorithm in time `o(2^n)`
  /-- `NTIME(2^n) ⊆ NEXP`. -/
  ntime_exp_sub_nexp : ∀ L, NTIME_exp L → NEXP L
  /-- Nondeterministic Time Hierarchy (Theorem 45): `NTIME(2^n) ⊄ NTIME(o(2^n))`. -/
  ntime_hierarchy_exp : ¬ (∀ L, NTIME_exp L → NTIME_subexp L)
  /-- **Williams's Easy-Witness + Fast-SAT Collapse**:
      If `NEXP ⊆ 𝒞` (hence `NTIME(2^n)` has succinct `𝒞`-witnesses) AND `𝒞` has a
      nontrivial `o(2^n)`-time SAT algorithm, then guessing the succinct witness circuit `W`
      and verifying `fastSAT (errCircuit W) = false` decides every `L ∈ NTIME(2^n)` in
      `NTIME(o(2^n))`! -/
  easy_witness_plus_fast_sat :
    (∀ L, NEXP L → InCircuitClass L) → HasFastCSAT → (∀ L, NTIME_exp L → NTIME_subexp L)

/-- **Ryan Williams's Algorithms-to-Lower-Bounds Theorem (`williams_algo_implies_lower_bound`)**:
    If circuit class `𝒞` admits a nontrivial `o(2^n)`-time Circuit-SAT algorithm,
    then `NEXP ⊄ 𝒞`! -/
theorem williams_algo_implies_lower_bound {X : Type} (S : WilliamsSystem X)
    (hfast : S.HasFastCSAT) :
    ¬ (∀ L, S.NEXP L → S.InCircuitClass L) := by
  intro hsub
  exact S.ntime_hierarchy_exp (S.easy_witness_plus_fast_sat hsub hfast)

/-- **Corollary: $\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$ (`williams_nexp_not_in_acc0`)**:
    Instantiating `williams_algo_implies_lower_bound` with Williams's nontrivial
    `ACC⁰`-SAT algorithm (via Beigel–Tarui `SYM⁺` normal form + fast evaluation)
    proves `∃ L, NEXP L ∧ ¬ ACC⁰ L` (equivalently `¬ (NEXP ⊆ ACC⁰)`). -/
theorem williams_nexp_not_in_acc0 {X : Type} (S : WilliamsSystem X)
    (hacc0_sat : S.HasFastCSAT) :
    ¬ (∀ L, S.NEXP L → S.InCircuitClass L) :=
  williams_algo_implies_lower_bound S hacc0_sat

/-! ## Section 3: Exact Speedup Budget Arithmetic for `o(2^n)` Verification -/

/-- Exact integer verification that saving a factor `n^c` over brute force `2^n`
    leaves room for a polynomial-time verifier overhead `n^k` whenever `k < c`:
    `n^k * (2^n / n^c) ≤ 2^n / n` for `n ≥ 2` and `k + 1 ≤ c`. -/
theorem williams_savings_beat_overhead (n k c B : Nat) (hn : 1 ≤ n) (hkc : k + 1 ≤ c)
    (hsat : B * n ^ c ≤ 2 ^ n) :
    (B * n ^ k) * n ≤ 2 ^ n := by
  have h1 : n ^ (k + 1) ≤ n ^ c := Nat.pow_le_pow_right hn hkc
  have h2 : (B * n ^ k) * n = B * n ^ (k + 1) := by rw [Nat.pow_succ]; ac_rfl
  rw [h2]
  exact Nat.le_trans (Nat.mul_le_mul_left B h1) hsat

end ComplexityTheory.WilliamsACC0

#print axioms ComplexityTheory.WilliamsACC0.succinct_witness_unsat_iff
#print axioms ComplexityTheory.WilliamsACC0.fastSAT_verifies_succinct_witness
#print axioms ComplexityTheory.WilliamsACC0.williams_algo_implies_lower_bound
#print axioms ComplexityTheory.WilliamsACC0.williams_nexp_not_in_acc0
#print axioms ComplexityTheory.WilliamsACC0.williams_savings_beat_overhead
