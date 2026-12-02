# Valiant–Skyum–Berkowitz–Rackoff (VSBR) Algebraic Circuit Depth Reduction

## Historical Context

In 1983, **Leslie G. Valiant, Sven Skyum, Stuart Berkowitz, and Charles Rackoff** proved that every algebraic circuit of size $s$ computing a multivariate polynomial of formal degree $d$ can be balanced into an equivalent algebraic circuit of depth $O(\log s \cdot \log d + \log^2 d)$ (in particular, $O(\log^2 s)$ when $d = \mathrm{poly}(s)$, placing $\mathbf{VP}$ inside algebraic $\mathbf{NC}^2$).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.VSBRDepthReduction`), we formalize acyclic algebraic DAG circuits (`DAGCirc`, `evalAux`, `degAux`), the degree-threshold frontier (`isFrontier`), the constant residual (`constPart`), and the linear derivative polynomial (`deriv`), and prove:

1. **VSBR Fundamental Decomposition (`vsbr_decomp_eq`)**:
   For every gate $v < s$ with $\deg(v) \le 2m$,
   $$\mathrm{eval}(v) = \mathrm{constPart}(m, v) + \sum_{w < s} \mathrm{deriv}(m, w, v) \cdot \mathrm{frontierVal}(m, w).$$

2. **Recursive Degree-Halving Depth Bound (`vsbr_depth_bound`)**:
   Recursively halving the degree threshold ($d \mapsto \lfloor d/2 \rfloor$) and summing $\le s$ frontier terms in a binary tree yields an equivalent circuit of depth
   $$\mathrm{vsbrDepth}(s, d) \le (\lfloor \log_2 d \rfloor + 1)(\lfloor \log_2 s \rfloor + 3).$$

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/82-vsbr-depth-reduction/Theorem.lean` (exit code 0, zero warnings).
