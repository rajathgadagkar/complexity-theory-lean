# Proof Walkthrough & History — Theorem 20: Barrington's Theorem

## Historical Context

In 1989, David A. Mix Barrington stunned the complexity theory community by refuting the prevailing conjecture that bounded-width branching programs are strictly weaker than $\mathbf{NC}^1$ (logarithmic-depth fan-in-2 Boolean circuits). Barrington proved that **width-5 permutation branching programs** of polynomial length compute **every** language in $\mathbf{NC}^1$ (indeed, $\mathbf{NC}^1 = \mathrm{BWBP}_5$).

The key algebraic insight is that the symmetric group $S_5$ is **non-solvable** (unlike $S_3$ and $S_4$): its 5-cycles are closed under taking commutators, enabling a recursive depth-$d \mapsto 4^d$ simulation of arbitrary Boolean formulas.

## Proof Architecture

The entire formalization is constructive and uses **zero `Classical.choice`** (`[propext, Quot.sound]`):

1. **Concrete Symmetric Group $S_5$ (`Perm5`):**
   - Represents permutations of `Fin 5` as bundled bijections with two-sided inverses, proving all group laws (`mul_assoc`, `id_mul`, `mul_id`, `mul_inv`, `inv_mul`, `inv_mul_rev`) directly in the kernel.
2. **Non-Solvability Witness (`five_cycle_commutator`):**
   - Defines `cycle0 = (0 1 2 3 4)` and `cycleB = (0 1 3 4 2)`, verifying purely by kernel `rfl` over `Fin 5` that `[cycle0, cycleB] = (0 4 1 3 2)` is conjugate to `cycle0` via `tauC`.
   - Conjugating by $\gamma = \tau \cdot \tau_C^{-1}$ decomposes *every* 5-cycle $\sigma = \tau \cdot \mathrm{cycle0} \cdot \tau^{-1}$ as a commutator $\sigma = a \cdot b \cdot a^{-1} \cdot b^{-1}$ of two 5-cycles $a, b \in S_5$.
3. **Permutation Branching Program Algebra (`PBP`):**
   - Concatenation (`P ++ Q`) multiplies output permutations (`PBP.eval_append`).
   - Reversal-inversion (`PBP.invert P`) inverts output permutations while preserving length (`PBP.eval_invert`).
   - Right-multiplying the final instruction (`PBP.postMul ρ P`) handles negation (`sigmaComputes_not`) with **zero length overhead**.
4. **Barrington's Theorem (`barringtons_theorem`):**
   - Structural induction on `Formula n` (`var`, `not`, `and`, `or`):
     - `var i`: length $1 = 4^0$.
     - `not F`: negate via `postMul σ` on a $\sigma^{-1}$-program (length unchanged).
     - `and F₁ F₂`: write $\sigma = a \cdot b \cdot a^{-1} \cdot b^{-1}$ and emit $P_1 \mathbin{++} P_2 \mathbin{++} P_1^{-1} \mathbin{++} P_2^{-1}$ of length $\le 4 \cdot 4^{\max(d_1, d_2)} = 4^{\max(d_1, d_2) + 1}$.
     - `or F₁ F₂`: De Morgan $\neg(\neg F_1 \land \neg F_2)$ with zero extra depth!

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Every 5-cycle is non-identity | `is5Cycle_ne_id` |
| Every 5-cycle is a commutator of 5-cycles | `five_cycle_commutator` |
| Program inversion & concatenation laws | `PBP.eval_append`, `PBP.eval_invert`, `PBP.eval_postMul` |
| Barrington's Theorem ($\text{length} \le 4^{\mathrm{depth}(F)}$) | `barringtons_theorem` |
