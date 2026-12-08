# Grover's Algorithm — Reflection Dynamics & Zalka Optimality Core (1996 / 1999)

## Historical Context

Lov Grover (1996) discovered an $O(\sqrt{N})$ quantum search algorithm based on alternating reflections across the unmarked subspace and the uniform superposition $|u\rangle$. Bennett, Bernstein, Brassard, and Vazirani (1997) and Christof Zalka (1999) proved that $\Omega(\sqrt{N})$ queries are strictly necessary for unstructured quantum search.

## Proof Walkthrough

1. **Oracle & Diffusion Involutions and Unitarity (`oracleRefl_involutive`, `oracleRefl_preserves_norm`, `diffusionOp_involutive`, `diffusionOp_preserves_norm`)**:
   - Using cleared denominators over $\mathbb{Z}$, the phase oracle $O_S$ and scaled diffusion operator $N \cdot D(v)_x = 2\sum_y v_y - N v_x$ satisfy $O_S^2 = I$, $(N D)^2 = N^2 I$, $\|O_S v\|^2 = \|v\|^2$, and $\|N D v\|^2 = N^2 \|v\|^2$.

2. **Exact 2D Invariant Subspace Recurrence (`grover_2d_invariant_subspace`)**:
   - On any state taking amplitude $a$ on the $k$ marked elements and $b$ on the $N - k$ unmarked elements, one Grover iteration $N \cdot (D \circ O_S)$ preserves the 2D subspace with exact recurrence:
     $$a' = (N - 2k)a + 2(N - k)b, \qquad b' = -2k a + (N - 2k)b.$$

3. **Zalka / BBBV Hybrid Cauchy–Schwarz & $\Omega(\sqrt{N})$ Lower Bound (`zalka_cauchy_schwarz`, `grover_sqrt_n_lower_bound`)**:
   - The discrete Cauchy–Schwarz inequality $(\sum_{t<T} \delta_t)^2 \le T \sum_{t<T} \delta_t^2$ implies that if $T$ queries produce total squared state divergence $\sum_{x<N} D_x^2 \ge c N$ while unit-norm states bound total per-step query weight $\sum_{x,t} \delta_{x,t}^2 \le T$, then $c N \le T^2$ (i.e., $T \ge \sqrt{c N}$).

## Lean 4 Formalization Mapping

- `normSq`, `oracleRefl`, `diffusionOp`.
- `oracleRefl_involutive`, `oracleRefl_preserves_norm`, `diffusionOp_involutive`, `diffusionOp_preserves_norm`, `grover_2d_invariant_subspace`, `zalka_cauchy_schwarz`, `grover_sqrt_n_lower_bound`.
