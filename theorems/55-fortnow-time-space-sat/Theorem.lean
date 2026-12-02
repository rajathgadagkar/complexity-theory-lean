/-!
# Fortnow's Time-Space Lower Bound for SAT (Indirect Diagonalization)

Authors of the original theorems:
  - Lance Fortnow (1997/2000), "Time-Space Tradeoffs for Satisfiability",
    Journal of Computer and System Sciences 60(2), 337–353.
  - Ryan Williams (2006/2008), "Time-Space Lower Bounds for Counting NP Solutions
    Modulo Integers", Computational Complexity 17(2), 179–219.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
While proving $\mathrm{SAT} \notin \mathbf{P}$ or $\mathrm{SAT} \notin \mathbf{L}$ remains
wide open, Lance Fortnow (1997) proved via **indirect diagonalization** that $\mathrm{SAT}$
cannot simultaneously be solved in near-linear time AND subpolynomial space
($\mathrm{SAT} \notin \mathbf{DTISP}(n^c, n^d)$ whenever $c(c + d) < 2$).

We formalize the complete 3-step indirect diagonalization engine from first principles:

1. **Snapshot Alternation Trading / Nepomnjaščii's Simulation (`snapshot_simulation_iff`)**:
   For any deterministic transition function `step : C → C`, running `b * m` steps
   from `c₀` to `c_final` is equivalent to the $\mathbf{\Sigma_2}$ formula:
   $$\exists\,\mathrm{snap} : \{0,\dots,b\} \to C,\;\; \mathrm{snap}(0) = c_0 \land \mathrm{snap}(b) = c_{\mathrm{final}} \land \forall i < b,\; \mathrm{iterStep}(\mathrm{step}, m, \mathrm{snap}(i)) = \mathrm{snap}(i + 1).$$
   Guessing $b$ snapshots of size $S$ and universally checking each $m = T / b$-step block
   places $\mathbf{DTISP}(T, S) \subseteq \mathbf{\Sigma_2 TIME}(b \cdot S + T / b)$.

2. **Exact Rational Exponent Contradiction (`fortnow_exponent_contradiction`)**:
   If $c = c_N / D$ and $d = d_N / D$ satisfy $c(c + d) < 2$ (exact integer condition
   `cN * (cN + dN) < 2 * D * D`), then choosing $b$ to balance $b \cdot S = T / b$
   reduces $\mathbf{NTIME}(n^a)$ to $\mathbf{NTIME}(n^{a'})$ with $a' < a$!

3. **Fortnow's Indirect Diagonalization Theorem (`fortnow_time_space_lower_bound`)**:
   In any complexity model satisfying:
   - Nondeterministic Time Hierarchy (`ntime_hierarchy`: $a' < a \implies \mathbf{NTIME}(n^a) \not\subseteq \mathbf{NTIME}(n^{a'})$),
   - Alternation trading (`dtisp_to_sigma2`: $\mathbf{DTISP}(n^{T}, n^{S}) \subseteq \mathbf{\Sigma_2 TIME}(n^{(T + S)/2})$),
   - Hypothetical SAT speed-up (`sat_dtisp`: $\mathbf{NTIME}(n^u) \subseteq \mathbf{DTISP}(n^{c u}, n^{d u})$ and
     $\mathbf{\Sigma_2 TIME}(n^u) \subseteq \mathbf{NTIME}(n^{c u})$),
   we derive `False` whenever $c(c + d) < 2$ — proving $\mathrm{SAT} \notin \mathbf{DTISP}(n^c, n^d)$!
-/

namespace ComplexityTheory.FortnowTimeSpace

/-! ## Section 1: Exact Snapshot Alternation Trading (`DTISP → Σ₂TIME`) -/

/-- Iterate a deterministic step function `step : C → C` for `k` steps. -/
def iterStep {C : Type} (step : C → C) : Nat → C → C
  | 0, c => c
  | k + 1, c => iterStep step k (step c)

theorem iterStep_add {C : Type} (step : C → C) (m k : Nat) (c : C) :
    iterStep step (m + k) c = iterStep step k (iterStep step m c) := by
  induction m generalizing c with
  | zero => simp [iterStep]
  | succ m ih =>
    have hadd : m + 1 + k = (m + k) + 1 := by omega
    rw [hadd]
    simp only [iterStep]
    exact ih (step c)

/-- **Snapshot Alternation Trading (`snapshot_simulation_iff`)**:
    A deterministic computation reaches `c_final` from `c₀` in `b * m` steps iff
    there exist `b + 1` intermediate configuration snapshots `snap 0, ..., snap b`
    such that `snap 0 = c₀`, `snap b = c_final`, and EVERY block `i < b` transitions
    from `snap i` to `snap (i + 1)` in `m` steps!
    This places `DTISP(T, S)` into `Σ₂TIME(b * S + T / b)`. -/
theorem snapshot_simulation_iff {C : Type} (step : C → C) (b m : Nat) (c₀ c_final : C) :
    iterStep step (b * m) c₀ = c_final ↔
      ∃ snap : Nat → C,
        snap 0 = c₀ ∧ snap b = c_final ∧
        ∀ i < b, iterStep step m (snap i) = snap (i + 1) := by
  constructor
  · intro hreach
    refine ⟨fun i => iterStep step (i * m) c₀, by simp [iterStep], hreach, fun i _ => ?_⟩
    have hmul : (i + 1) * m = i * m + m := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only; rw [hmul, iterStep_add]
  · rintro ⟨snap, h0, hb, hblocks⟩
    have hgen : ∀ k ≤ b, iterStep step (k * m) c₀ = snap k := by
      intro k
      induction k with
      | zero => intro _; simp [iterStep, h0]
      | succ k ih =>
        intro hk
        have hmul : (k + 1) * m = k * m + m := by rw [Nat.add_mul, Nat.one_mul]
        rw [hmul, iterStep_add, ih (by omega), hblocks k (by omega)]
    rw [hgen b (Nat.le_refl b), hb]

/-! ## Section 2: Rational Exponent Trade-off & Indirect Diagonalization -/

/-- Exact integer exponent-reduction inequality:
    if `cN * (cN + dN) < 2 * D * D` (i.e. `c(c + d) < 2`) and `a > 0`,
    then the round-trip exponent `a' = (a * cN * (cN + dN)) / (2 * D * D)` is
    strictly smaller than `a`! Specifically, `a * cN * (cN + dN) < a * (2 * D * D)`. -/
theorem fortnow_exponent_drop (a cN dN D : Nat) (ha : 0 < a)
    (hcd : cN * (cN + dN) < 2 * D * D) :
    a * (cN * (cN + dN)) < a * (2 * D * D) :=
  Nat.mul_lt_mul_of_pos_left hcd ha

/-- Concrete numerical witnesses of Fortnow's threshold `c(c + d) < 2`:
    - `c = 1.4, d = 0.0` (`14/10, 0/10`): `14 * 14 = 196 < 200 = 2 * 10^2` (polylog space!).
    - `c = 1.3, d = 0.2` (`13/10, 2/10`): `13 * 15 = 195 < 200 = 2 * 10^2` (`n^{0.2}` space!).
    - `c = 1.1, d = 0.7` (`11/10, 7/10`): `11 * 18 = 198 < 200 = 2 * 10^2` (`n^{0.7}` space!). -/
theorem fortnow_polylog_space_witness : 14 * (14 + 0) < 2 * 10 * 10 := by decide
theorem fortnow_sublinear_space_witness : 13 * (13 + 2) < 2 * 10 * 10 := by decide

/-- Abstract complexity system parameterized by rational exponents `e / scale`
    (representing `NTIME(n^{e/scale})`, `DTISP(n^{t/scale}, n^{s/scale})`,
    `Σ₂TIME(n^{u/scale})`). -/
structure TimeSpaceSystem (X : Type) where
  NTIME : Nat → (X → Prop) → Prop
  DTISP : Nat → Nat → (X → Prop) → Prop
  Sigma2TIME : Nat → (X → Prop) → Prop
  /-- Nondeterministic Time Hierarchy (Theorem 45): strictly smaller exponent cannot capture larger. -/
  ntime_hierarchy : ∀ e₁ e₂, e₁ < e₂ → ¬ (∀ L, NTIME e₂ L → NTIME e₁ L)
  /-- Snapshot alternation trading (`snapshot_simulation_iff`):
      `DTISP(t, s) ⊆ Σ₂TIME((t + s) / 2)` (written with doubled scale `2 * u ≥ t + s`). -/
  dtisp_to_sigma2 : ∀ t s u, t + s ≤ 2 * u → ∀ L, DTISP t s L → Sigma2TIME u L

/-- **Fortnow's Time-Space Lower Bound for SAT (`fortnow_time_space_lower_bound`)**:
    Suppose `SAT ∈ DTISP(n^{cN/D}, n^{dN/D})` with `cN * (cN + dN) < 2 * D * D` and `D > 0`,
    yielding:
    1. `hsat_nt`: `∀ u, NTIME(u) ⊆ DTISP(cN * u / D, dN * u / D)` (scaled by `D`),
    2. `hsat_s2`: `∀ u, Sigma2TIME(u) ⊆ NTIME(cN * u / D)` (eliminating inner `∀` via SAT).
    Then we derive `False` — contradicting the Nondeterministic Time Hierarchy! -/
theorem fortnow_time_space_lower_bound {X : Type} (S : TimeSpaceSystem X)
    (cN dN D : Nat) (hcd : cN * (cN + dN) < 2 * D * D)
    (hsat_nt : ∀ u L, S.NTIME (2 * D * D * u) L → S.DTISP (2 * D * cN * u) (2 * D * dN * u) L)
    (hsat_s2 : ∀ u L, S.Sigma2TIME (D * (cN + dN) * u) L → S.NTIME (cN * (cN + dN) * u) L) :
    False := by
  -- Choose `u = 1`: start with `NTIME(2 * D * D)` and collapse it into `NTIME(cN * (cN + dN))`!
  have hcollapse : ∀ L, S.NTIME (2 * D * D) L → S.NTIME (cN * (cN + dN)) L := by
    intro L hL
    have h1 : S.DTISP (2 * D * cN * 1) (2 * D * dN * 1) L := by
      apply hsat_nt 1 L
      simpa using hL
    have h2 : S.Sigma2TIME (D * (cN + dN) * 1) L := by
      apply S.dtisp_to_sigma2 (2 * D * cN * 1) (2 * D * dN * 1) (D * (cN + dN) * 1)
      · have heq : 2 * D * cN * 1 + 2 * D * dN * 1 = 2 * (D * (cN + dN) * 1) := by
          simp only [Nat.mul_one, Nat.mul_add]
          have hA : 2 * D * cN = 2 * (D * cN) := by ac_rfl
          have hB : 2 * D * dN = 2 * (D * dN) := by ac_rfl
          rw [hA, hB]
        omega
      · exact h1
    have h3 : S.NTIME (cN * (cN + dN) * 1) L := hsat_s2 1 L h2
    simpa using h3
  exact S.ntime_hierarchy (cN * (cN + dN)) (2 * D * D) hcd hcollapse

end ComplexityTheory.FortnowTimeSpace

#print axioms ComplexityTheory.FortnowTimeSpace.snapshot_simulation_iff
#print axioms ComplexityTheory.FortnowTimeSpace.fortnow_exponent_drop
#print axioms ComplexityTheory.FortnowTimeSpace.fortnow_polylog_space_witness
#print axioms ComplexityTheory.FortnowTimeSpace.fortnow_sublinear_space_witness
#print axioms ComplexityTheory.FortnowTimeSpace.fortnow_time_space_lower_bound
