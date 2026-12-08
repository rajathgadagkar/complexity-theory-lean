# Holevo's Capacity Bound Core — Orthogonal State Packing & Unitary Invariance (1973)

## Historical Context

Alexander S. Holevo (1973) established the fundamental upper bound on the classical information capacity of a quantum channel: $n$ qubits (a Hilbert space of dimension $d = 2^n$) can convey at most $n$ classical bits of accessible information. In particular, at most $d$ mutually orthogonal quantum states can be packed into a $d$-dimensional space.

## Proof Walkthrough

1. **Unitary / Orthogonal Invariance of Hilbert–Schmidt Inner Product (`orthogonal_hsInner_invariant`)**:
   - Defining `hsInner A B = Tr(Aᵀ B) = ∑_{i, j} A_{i,j} B_{i,j}` and `IsOrthogonal U` ($U^\top U = I$), expanding `(U A)_{i,j} (U B)_{i,j}` and summing over $i$ first collapses $\sum_i U_{i,k} U_{i,l} = \delta_{k,l}$, yielding $\mathrm{Tr}((UA)^\top (UB)) = \mathrm{Tr}(A^\top B)$.

2. **Cleared-Denominator Bessel Inequality (`bessel_orthogonal_bound`)**:
   - For $M$ pairwise orthogonal vectors $v_0, \dots, v_{M-1} \in \mathbb{Z}^d$ of equal squared norm $L > 0$, expanding the non-negative squared norm of the residual vector $r = L w - \sum_{k < M} \langle w, v_k \rangle v_k$ yields $L^2 \|w\|^2 - L \sum_{k < M} \langle w, v_k \rangle^2 \ge 0$. Cancelling $L > 0$ gives $\sum_{k < M} \langle w, v_k \rangle^2 \le L \|w\|^2$.

3. **Holevo Orthogonal State Packing Bound (`holevo_orthogonal_packing_bound`)**:
   - Applying Bessel's inequality to each standard basis vector $e_i$ ($i < d$) and summing over $i$ yields $M \cdot L = \sum_{k < M} \|v_k\|^2 \le d \cdot L$. Cancelling $L > 0$ proves $M \le d$ (for $n$ qubits with $d = 2^n$, at most $2^n$ perfectly distinguishable classical messages, i.e., $\le n$ bits).

## Lean 4 Formalization Mapping

- `inner`, `normSq`, `matMul`, `hsInner`, `IsOrthogonal`.
- `orthogonal_hsInner_invariant`, `bessel_orthogonal_bound`, `holevo_orthogonal_packing_bound`.
