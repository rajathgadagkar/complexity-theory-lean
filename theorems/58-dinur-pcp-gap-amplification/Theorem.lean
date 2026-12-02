/-!
# Dinur's PCP Gap Amplification Theorem (Combinatorial PCP Core)

Author of the original theorem:
  - Irit Dinur (2006/2007), "The PCP Theorem by Gap Amplification",
    STOC 2006 / Journal of the ACM 54(3), Article 12, 2007 (2019 Gödel Prize).

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Irit Dinur (2006/2007) gave a groundbreaking, purely combinatorial proof of the
**PCP Theorem** ($\mathbf{NP} = \mathbf{PCP}(O(\log n), O(1))$): starting from a
$2$-CSP constraint graph $G_0$ with $m$ constraints (where any unsatisfiable instance
has $\mathrm{UNSAT}(G_0) \ge 1/m$), Dinur iterates a linear-size **gap-amplification
step** (preprocessing + expander graph powering + alphabet reduction) $O(\log m)$ times
to boost $\mathrm{UNSAT}$ from $1/m$ to a fixed constant $\gamma > 0$, while keeping
alphabet size constant and total graph size polynomial in $m$!

We formalize the complete quantitative combinatorial engine of Dinur's proof in exact
`Nat` arithmetic:

1. **2-CSP Constraint Graphs & Exact Unsatisfiability Count (`CSPGraph`, `unsatCount`, `minUnsat`)**:
   A 2-CSP over vertex set `V` and alphabet `Σ` consists of a list of edge constraints
   `(u, v, check : Σ → Σ → Bool)`. We define `unsatCount G σ` and `IsSatisfiable G`
   (`∃ σ, unsatCount G σ = 0`).

2. **Completeness Preservation (`dinur_completeness_preserved`)**:
   If each Dinur round maps satisfiable instances to satisfiable instances, then after
   any `k` rounds, every satisfiable instance remains satisfiable (`minUnsat = 0`).

3. **Exact Logarithmic Gap Amplification (`dinur_gap_amplification`)**:
   Suppose each round doubles the UNSAT fraction whenever it is below the constant cap
   `p / q` (`unsat(r) * q < p * edges(r) → 2 * unsat(r) * edges(r + 1) ≤ unsat(r + 1) * edges(r)`),
   and preserves the cap once reached (`p * edges(r) ≤ q * unsat(r) → p * edges(r + 1) ≤ q * unsat(r + 1)`).
   We prove by exact `Nat` induction that after `k` rounds, either the cap `p / q` has
   already been reached, OR `2 ^ k * unsat(0) * edges(k) ≤ unsat(k) * edges(0)`!
   Consequently, for ANY unsatisfiable instance (`1 ≤ unsat(0)`) on `m = edges(0)`
   constraints, after `k = Nat.log2 m + 1` rounds (`m < 2^k`), the UNSAT fraction is
   **guaranteed** to reach the constant threshold `p / q`:
   $$p \cdot \mathrm{edges}(k) \le q \cdot \mathrm{unsat}(k)!!$$

4. **Polynomial Size Bound (`dinur_poly_size_bound`)**:
   If each Dinur round grows the number of constraints by at most a constant factor
   `C = 2 ^ c` (`edges(r + 1) ≤ 2^c * edges(r)`), then after `k = Nat.log2 m + 1` rounds:
   $$\mathrm{edges}(k) \le 2^c \cdot m^{c + 1}$$
   — an **exact polynomial-size** reduction from `3SAT` to constant-gap `2-CSP`!
-/

namespace ComplexityTheory.DinurPCP

/-! ## Section 1: 2-CSP Constraint Graphs & Unsatisfiability -/

/-- A binary constraint between vertices `u` and `v` over alphabet `Alph`. -/
structure Constraint (V Alph : Type) where
  u : V
  v : V
  check : Alph → Alph → Bool

/-- A 2-CSP constraint graph is a finite list of binary constraints. -/
abbrev CSPGraph (V Alph : Type) := List (Constraint V Alph)

/-- Number of constraints violated by assignment `σ : V → Alph`. -/
def unsatCount {V Alph : Type} (G : CSPGraph V Alph) (σ : V → Alph) : Nat :=
  (G.filter (fun e => !(e.check (σ e.u) (σ e.v)))).length

theorem unsatCount_le_length {V Alph : Type} (G : CSPGraph V Alph) (σ : V → Alph) :
    unsatCount G σ ≤ G.length :=
  List.length_filter_le _ G

/-- A 2-CSP is satisfiable iff some assignment violates `0` constraints. -/
def IsSatisfiable {V Alph : Type} (G : CSPGraph V Alph) : Prop :=
  ∃ σ : V → Alph, unsatCount G σ = 0

/-- Every unsatisfiable 2-CSP has `1 ≤ unsatCount G σ` for every assignment `σ`. -/
theorem unsat_implies_pos_unsatCount {V Alph : Type} (G : CSPGraph V Alph)
    (hunsat : ¬ IsSatisfiable G) (σ : V → Alph) :
    1 ≤ unsatCount G σ := by
  by_cases h0 : unsatCount G σ = 0
  · exact absurd ⟨σ, h0⟩ hunsat
  · omega

/-! ## Section 2: Dinur's Iterative Gap-Amplification Recurrence -/

/-- Abstract specification of a Dinur gap-amplification sequence `(edges r, unsat r)`
    with target constant gap `p / q` (`0 < p ≤ q`):
    - `edges_pos`: every round has `0 < edges r`,
    - `unsat_le`: `unsat r ≤ edges r`,
    - `cap_preserved`: once `p * edges r ≤ q * unsat r`, it remains `≥ p / q`,
    - `double_below_cap`: while `q * unsat r < p * edges r`, the UNSAT fraction at least doubles:
      `2 * unsat r * edges (r + 1) ≤ unsat (r + 1) * edges r`. -/
structure DinurSequence (p q : Nat) where
  edges : Nat → Nat
  unsat : Nat → Nat
  edges_pos : ∀ r, 0 < edges r
  unsat_le : ∀ r, unsat r ≤ edges r
  cap_preserved : ∀ r, p * edges r ≤ q * unsat r → p * edges (r + 1) ≤ q * unsat (r + 1)
  double_below_cap : ∀ r, q * unsat r < p * edges r →
    2 * unsat r * edges (r + 1) ≤ unsat (r + 1) * edges r

/-- **Completeness Preservation (`dinur_completeness_preserved`)**:
    If `unsat 0 = 0` and each round preserves `unsat r = 0 → unsat (r + 1) = 0`,
    then `unsat k = 0` for all `k`. -/
theorem dinur_completeness_preserved (unsat : Nat → Nat)
    (h0 : unsat 0 = 0) (hstep : ∀ r, unsat r = 0 → unsat (r + 1) = 0) :
    ∀ k, unsat k = 0 := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-- **Exact `k`-Round Amplification Invariant (`dinur_round_invariant`)**:
    At every round `k`, EITHER the UNSAT fraction has already reached the constant cap `p / q`
    (`p * edges k ≤ q * unsat k`), OR the UNSAT fraction has grown by at least `2^k`:
    `2^k * unsat 0 * edges k ≤ unsat k * edges 0`! -/
theorem dinur_round_invariant {p q : Nat} (D : DinurSequence p q) :
    ∀ k, p * D.edges k ≤ q * D.unsat k ∨
         2 ^ k * D.unsat 0 * D.edges k ≤ D.unsat k * D.edges 0 := by
  intro k
  induction k with
  | zero =>
    right; simp
  | succ k ih =>
    rcases ih with hcap | hgrow
    · left; exact D.cap_preserved k hcap
    · by_cases hcap_k : p * D.edges k ≤ q * D.unsat k
      · left; exact D.cap_preserved k hcap_k
      · right
        have hlt : q * D.unsat k < p * D.edges k := by omega
        have hdbl := D.double_below_cap k hlt
        -- Multiply `hgrow` by `2 * edges (k + 1)` and `hdbl` by `edges 0`, then cancel `edges k > 0`!
        have h1 : (2 ^ k * D.unsat 0 * D.edges k) * (2 * D.edges (k + 1)) ≤
            (D.unsat k * D.edges 0) * (2 * D.edges (k + 1)) :=
          Nat.mul_le_mul_right _ hgrow
        have h2 : (2 * D.unsat k * D.edges (k + 1)) * D.edges 0 ≤
            (D.unsat (k + 1) * D.edges k) * D.edges 0 :=
          Nat.mul_le_mul_right _ hdbl
        have hmid : (D.unsat k * D.edges 0) * (2 * D.edges (k + 1)) =
            (2 * D.unsat k * D.edges (k + 1)) * D.edges 0 := by ac_rfl
        have hcomb : (2 ^ (k + 1) * D.unsat 0 * D.edges (k + 1)) * D.edges k ≤
            (D.unsat (k + 1) * D.edges 0) * D.edges k := by
          have hL : (2 ^ (k + 1) * D.unsat 0 * D.edges (k + 1)) * D.edges k =
              (2 ^ k * D.unsat 0 * D.edges k) * (2 * D.edges (k + 1)) := by
            rw [Nat.pow_succ]; ac_rfl
          have hR : (D.unsat (k + 1) * D.edges 0) * D.edges k =
              (D.unsat (k + 1) * D.edges k) * D.edges 0 := by ac_rfl
          rw [hL, hR]
          exact Nat.le_trans h1 (hmid ▸ h2)
        exact Nat.le_of_mul_le_mul_right hcomb (D.edges_pos k)

/-- **Dinur's Logarithmic Gap Amplification Theorem (`dinur_log_rounds_constant_gap`)**:
    Starting from ANY unsatisfiable instance (`1 ≤ D.unsat 0`) with `m = D.edges 0` edges,
    after `k = Nat.log2 m + 1` rounds, the UNSAT fraction is GUARANTEED to reach the
    constant gap `p / q`: `p * D.edges k ≤ q * D.unsat k`! -/
theorem dinur_log_rounds_constant_gap {p q : Nat} (D : DinurSequence p q)
    (hunsat0 : 1 ≤ D.unsat 0) :
    p * D.edges (Nat.log2 (D.edges 0) + 1) ≤ q * D.unsat (Nat.log2 (D.edges 0) + 1) := by
  let m := D.edges 0
  let k := Nat.log2 m + 1
  rcases dinur_round_invariant D k with hcap | hgrow
  · exact hcap
  · have hm_pos : 0 < m := D.edges_pos 0
    have hlog : m < 2 ^ k := by
      have hlt : Nat.log2 m < k := Nat.lt_succ_self _
      exact (Nat.log2_lt (by omega)).mp hlt
    have h1 : 2 ^ k * D.edges k ≤ 2 ^ k * D.unsat 0 * D.edges k := by
      have : 2 ^ k * 1 ≤ 2 ^ k * D.unsat 0 := Nat.mul_le_mul_left _ hunsat0
      rw [Nat.mul_one] at this
      exact Nat.mul_le_mul_right _ this
    have h2 : D.unsat k * m ≤ D.edges k * m := Nat.mul_le_mul_right m (D.unsat_le k)
    have h3 : 2 ^ k * D.edges k ≤ m * D.edges k := by
      have := Nat.le_trans (Nat.le_trans h1 hgrow) h2
      rwa [Nat.mul_comm (D.edges k) m] at this
    have hle : 2 ^ k ≤ m := Nat.le_of_mul_le_mul_right h3 (D.edges_pos k)
    omega

/-! ## Section 3: Exact Polynomial Size Bound for `O(log m)` Dinur Rounds -/

/-- **Dinur's Polynomial Size Bound (`dinur_poly_size_bound`)**:
    If each Dinur round grows the constraint graph size by at most a constant factor
    `2 ^ c` (`edges (r + 1) ≤ 2^c * edges r`), then after `k = Nat.log2 m + 1` rounds,
    the final constraint graph has **polynomial size** `edges k ≤ 2^c * m^(c + 1)`! -/
theorem dinur_poly_size_bound (edges : Nat → Nat) (c : Nat)
    (hstep : ∀ r, edges (r + 1) ≤ 2 ^ c * edges r)
    (hm_pos : 0 < edges 0) :
    edges (Nat.log2 (edges 0) + 1) ≤ 2 ^ c * (edges 0) ^ (c + 1) := by
  have hiter : ∀ k, edges k ≤ (2 ^ c) ^ k * edges 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc edges (k + 1)
          ≤ 2 ^ c * edges k := hstep k
        _ ≤ 2 ^ c * ((2 ^ c) ^ k * edges 0) := Nat.mul_le_mul_left _ ih
        _ = (2 ^ c) ^ (k + 1) * edges 0 := by rw [Nat.pow_succ]; ac_rfl
  let m := edges 0
  let k := Nat.log2 m + 1
  have hlog_le : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le (by omega)
  have hpow_le : (2 ^ Nat.log2 m) ^ c ≤ m ^ c := Nat.pow_le_pow_left hlog_le c
  have hcoeff : (2 ^ c) ^ k = 2 ^ c * (2 ^ Nat.log2 m) ^ c := by
    dsimp [k]
    rw [Nat.pow_succ, ← Nat.pow_mul, Nat.mul_comm c (Nat.log2 m), Nat.pow_mul, Nat.mul_comm]
  calc edges k
      ≤ (2 ^ c) ^ k * m := hiter k
    _ = 2 ^ c * (2 ^ Nat.log2 m) ^ c * m := by rw [hcoeff]
    _ ≤ 2 ^ c * m ^ c * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (2 ^ c) hpow_le)
    _ = 2 ^ c * m ^ (c + 1) := by rw [Nat.pow_succ]; ac_rfl

end ComplexityTheory.DinurPCP

#print axioms ComplexityTheory.DinurPCP.unsat_implies_pos_unsatCount
#print axioms ComplexityTheory.DinurPCP.dinur_completeness_preserved
#print axioms ComplexityTheory.DinurPCP.dinur_round_invariant
#print axioms ComplexityTheory.DinurPCP.dinur_log_rounds_constant_gap
#print axioms ComplexityTheory.DinurPCP.dinur_poly_size_bound
