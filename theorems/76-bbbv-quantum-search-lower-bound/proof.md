# The BBBV Quantum Search Lower Bound ($\Omega(\sqrt{N})$ via Hybrid Argument)

## Historical Context

In 1997, **Charles H. Bennett**, **Ethan Bernstein**, **Gilles Brassard**, and **Umesh Vazirani** (BBBV) proved that any quantum query algorithm searching an unstructured database of $N$ items must make at least $\Omega(\sqrt{N})$ queries. This established the asymptotic optimality of Grover's (1996) quantum search algorithm and showed that relative to a random oracle, $\mathbf{NP} \not\subseteq \mathbf{BQP}$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.BBBVQuantumSearch`), we formalize the complete BBBV hybrid argument in exact integer arithmetic (`Int`) without floating point:

1. **Lagrange Cauchy–Schwarz Inequality (`cauchy_schwarz_ones`)**:
   $$\left(\sum_{t < T} a(t)\right)^2 \le T \cdot \sum_{t < T} a(t)^2.$$

2. **Hybrid Query Sensitivity Bound (`bbbv_hybrid_bound`)**:
   If $\mathrm{diff}(x) \ge 0$ satisfies $\mathrm{diff}(x) \le \sum_{t < T} 2 \cdot \mathrm{amp}(x, t)$, then
   $$\mathrm{diff}(x)^2 \le 4T \cdot \sum_{t < T} \mathrm{amp}(x, t)^2.$$

3. **BBBV $\Omega(\sqrt{N})$ Search Lower Bound (`bbbv_search_lower_bound`)**:
   If at each query step $t < T$ the empty-oracle query weights satisfy $\sum_{x < N} \mathrm{amp}(x, t)^2 \le W$, and every item $x < N$ has distinguishing distance $D \le \mathrm{diff}(x)^2$ with $\mathrm{diff}(x) \le \sum_{t < T} 2 \cdot \mathrm{amp}(x, t)$, then:
   $$N \cdot D \le 4 \cdot T^2 \cdot W.$$
   For normalized unit states ($W = 1$) and constant distinguishing distance ($D > 0$), this immediately implies $T = \Omega(\sqrt{N})$.

## Proof Structure

1. **Integer Sum Algebra**: Finite summations `sumFin` over `Nat → Int` with linearity, monotonicity, scaling, and double-sum exchange (`sumFin_swap`).
2. **Cauchy–Schwarz**: Proved by induction on $T$ using the non-negativity of $\sum_{t < T} (a(t) - a(T))^2$.
3. **Hybrid Aggregation**: Applying `bbbv_hybrid_bound` to each $x < N$, summing over $x$, swapping sums via `sumFin_swap`, and applying the unit-norm query weight bound $W$ per step yields $N \cdot D \le 4 T^2 W$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/76-bbbv-quantum-search-lower-bound/Theorem.lean` (exit code 0, zero warnings).
