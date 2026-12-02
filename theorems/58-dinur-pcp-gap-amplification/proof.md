# Dinur's PCP Gap Amplification Theorem (Combinatorial PCP Core)

## Historical Context

In 2006 (journal version JACM 2007, 2019 Gödel Prize), **Irit Dinur** published *"The PCP Theorem by Gap Amplification"*, revolutionizing the proof of the PCP Theorem ($\mathbf{NP} = \mathbf{PCP}(O(\log n), O(1))$) with a purely combinatorial iterative construction. Starting from any $2$-CSP constraint graph $G_0$ with $m$ constraints (where an unsatisfiable instance has $\mathrm{UNSAT}(G_0) \ge 1/m$), Dinur applies a linear-size **gap-amplification step** (preprocessing + expander graph powering + alphabet reduction) $O(\log m)$ times. Each round doubles the unsatisfiability fraction up to a constant cap $\gamma = p / q > 0$ while growing the number of constraints by at most a constant factor $C = 2^c$ and preserving satisfiability — turning an arbitrary $3\mathrm{SAT}$ instance into a polynomial-size constant-gap $2$-CSP!

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.DinurPCP`), we formalize the complete quantitative gap-amplification and size-control engine of Dinur's proof **100% constructively** (zero `Classical.choice`):

1. **2-CSP Constraint Graphs (`CSPGraph`, `unsatCount`, `unsat_implies_pos_unsatCount`)**:
   Every unsatisfiable 2-CSP has `1 ≤ unsatCount G σ` for every assignment `σ`.

2. **Perfect Completeness Preservation (`dinur_completeness_preserved`)**:
   If `unsat 0 = 0` and each round preserves satisfiability, then `unsat k = 0` for all `k` (**zero axioms**).

3. **Exact $k$-Round Amplification Invariant (`dinur_round_invariant`)**:
   For any `DinurSequence p q` (which doubles $\mathrm{UNSAT}$ whenever below $p/q$ and preserves the cap once reached), after $k$ rounds EITHER $p \cdot \mathrm{edges}(k) \le q \cdot \mathrm{unsat}(k)$, OR
   $$2^k \cdot \mathrm{unsat}(0) \cdot \mathrm{edges}(k) \le \mathrm{unsat}(k) \cdot \mathrm{edges}(0).$$

4. **Logarithmic Constant-Gap Guarantee (`dinur_log_rounds_constant_gap`)**:
   For ANY unsatisfiable instance (`1 ≤ unsat 0`) on $m = \mathrm{edges}(0)$ constraints, after $k = \lfloor \log_2 m \rfloor + 1$ rounds, the UNSAT fraction is guaranteed to reach the constant threshold $p/q$:
   $$p \cdot \mathrm{edges}(\lfloor \log_2 m \rfloor + 1) \le q \cdot \mathrm{unsat}(\lfloor \log_2 m \rfloor + 1).$$

5. **Exact Polynomial Size Bound (`dinur_poly_size_bound`)**:
   If each round grows the number of constraints by at most a constant factor $2^c$, then after $\lfloor \log_2 m \rfloor + 1$ rounds:
   $$\mathrm{edges}(\lfloor \log_2 m \rfloor + 1) \le 2^c \cdot m^{c + 1}.$$

## Proof Structure

1. **Amplification Invariant**: Induction on $k$, multiplying the doubling inequality by `edges 0` and canceling `edges k > 0`.
2. **Logarithmic Termination**: Since $m < 2^{\lfloor \log_2 m \rfloor + 1}$ (`Nat.log2_lt`), the non-capped branch contradicts $\mathrm{unsat}(k) \le \mathrm{edges}(k)$.
3. **Polynomial Size**: Since $2^{\lfloor \log_2 m \rfloor} \le m$ (`Nat.log2_self_le`), $(2^c)^{\lfloor \log_2 m \rfloor + 1} \cdot m \le 2^c \cdot m^{c + 1}$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/58-dinur-pcp-gap-amplification/Theorem.lean` (exit code 0, zero warnings).
