# The Baur–Strassen Theorem (1983): Reverse-Mode AD & Simultaneous Partial Derivatives

## Historical Context

Walter Baur and Volker Strassen (1983) proved that if an arithmetic circuit (straight-line program) of size $S$ computes a polynomial $f(x_1, \dots, x_n)$, then ALL $n$ partial derivatives $\partial f / \partial x_1, \dots, \partial f / \partial x_n$ can be computed simultaneously in size at most $5S$. This theorem underpins both algebraic circuit lower bounds (such as Strassen's $\Omega(n \log n)$ bound for $\sum x_i^d$) and modern reverse-mode automatic differentiation (backpropagation).

## Proof Walkthrough

1. **Reverse-Mode Adjoint Invariant (`backStep_invariant`)**:
   - Modeling exact partial derivatives via dual numbers `(val, deriv)` over $\mathbb{Z}$, each reverse step `backStep` propagates adjoint `w = adj[t]` to the inputs of gate `t` (`add`, `sub`, `mul`, `var`, `const`) while exactly preserving the bilinear chain-rule invariant
     $$\sum_{j < t} \mathrm{adj}'_j \cdot \frac{\partial v_j}{\partial x_k} + \mathrm{varAdj}'_k = \sum_{j \le t} \mathrm{adj}_j \cdot \frac{\partial v_j}{\partial x_k} + \mathrm{varAdj}_k.$$

2. **Simultaneous Gradient Correctness (`baur_strassen_correct`)**:
   - Inducting down from `m + 1` to `0` starting at `adj = δ_m` and `varAdj = 0` proves that a single backward pass computes `grad k = (val k m).2` simultaneously for every variable $k \in \mathrm{Fin}\ n$.

3. **$5\times$ Operation Bound (`baur_strassen_size_bound`)**:
   - Each gate incurs at most 4 backward arithmetic operations (`backStepOps g ≤ 4`), so forward + backward uses at most $S + 4S = 5S$ operations.

## Lean 4 Formalization Mapping

- `Gate`, `Gate.eval`, `Gate.evalDual`, `Gate.wf`, `backStep`, `backStepOps`, `reverseAD`, `reverseADOps`.
- `backStep_invariant`, `baur_strassen_correct`, `baur_strassen_size_bound`.
