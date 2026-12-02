# Theorem 8: The Space Hierarchy Theorem and $\mathbf{L} \subsetneq \mathbf{PSPACE}$

## Historical Context

In 1965, **Richard E. Stearns, Juris Hartmanis, and Philip M. Lewis II** (*"Hierarchies of memory limited computations"*, *IEEE Conference Record on Switching Circuit Theory and Logical Design (FOCS)*, pp. 179–190) established the **Space Hierarchy Theorem**: for any space-constructible function $g(n) \ge \log n$ and any $f(n) = o(g(n))$,
$$\mathbf{DSPACE}(f(n)) \subsetneq \mathbf{DSPACE}(g(n)).$$

Notice a striking contrast with the Time Hierarchy Theorem: simulating an arbitrary $k$-tape machine in a fixed universal machine incurs a logarithmic factor $O(T \log T)$ in **time**, whereas in **space** it incurs only a **constant factor** $C_M \cdot s(n)$ (by storing $k$ tracks of cells on a single work tape, plus a $2^{O(g(n))}$ step counter occupying $O(g(n))$ bits to detect infinite loops!). Consequently, the Space Hierarchy Theorem requires only $f(n) = o(g(n))$—with no logarithmic gap—and yields immediate unconditional separations such as **$\mathbf{L} \subsetneq \mathbf{PSPACE}$** and $\mathbf{DSPACE}(n^a) \subsetneq \mathbf{DSPACE}(n^b)$ for $a < b$.

---

## Theorem Statements

1. **Asymptotic Space Bounds:**
   - `log2_succ_littleO_id`: $\log_2 n + 1 = o(n)$.
   - `pow_littleO_pow`: $n^a = o(n^b)$ for $a < b$.
2. **Space Hierarchy Theorem (`space_hierarchy`):**
   If $g$ is space-constructible and $f(n) = o(g(n))$, then
   $$\mathbf{DSPACE}(f(n)) \subsetneq \mathbf{DSPACE}(g(n)).$$
3. **Corollaries:**
   - `dspace_poly_hierarchy`: $\mathbf{DSPACE}(n^a) \subsetneq \mathbf{DSPACE}(n^b)$ for $a < b$.
   - `l_strict_subset_pspace`: **$\mathbf{L} \subsetneq \mathbf{PSPACE}$** (via $\mathbf{L} = \mathbf{DSPACE}(\log n) \subsetneq \mathbf{DSPACE}(n) \subseteq \mathbf{PSPACE}$).

---

## Proof Overview

- **Space-Bounded Diagonalizer:** For space-constructible $g$, the diagonal machine $m_D$ lays out $O(g(|x|))$ work-tape cells, simulates $M_x(x)$ within that space budget while maintaining a binary step counter of $O(g(|x|))$ bits to abort any infinite loop, and flips $M_x(x)$'s output if it halts within the space budget.
- **Diagonal Contradiction:** If a machine $m$ decides $D$ in space $c \cdot f(n)$, then simulating $m$ requires at most $(C_m \cdot c) \cdot f(n)$ cells. Since $f(n) = o(g(n))$, choosing a padded encoding $\alpha$ of $m$ with $|\alpha| \ge N$ ensures $C_m \cdot \mathrm{space}(m, \alpha) \le g(|\alpha|)$, so $m_D(\alpha) = \neg m(\alpha)$, contradiction.
- **$\mathbf{L} \subsetneq \mathbf{PSPACE}$:** Applying `space_hierarchy` with $f(n) = \log_2 n + 1$ and $g(n) = n$ separates $\mathbf{L}$ from $\mathbf{DSPACE}(n) \subseteq \mathbf{PSPACE}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| $\log_2 n + 1 = o(n)$ | `ComplexityTheory.SpaceHierarchy.log2_succ_littleO_id` |
| $n^a = o(n^b)$ ($a < b$) | `ComplexityTheory.SpaceHierarchy.pow_littleO_pow` |
| Space Hierarchy Theorem | `ComplexityTheory.SpaceHierarchy.space_hierarchy` |
| $\mathbf{DSPACE}(n^a) \subsetneq \mathbf{DSPACE}(n^b)$ | `ComplexityTheory.SpaceHierarchy.dspace_poly_hierarchy` |
| $\mathbf{L} \subsetneq \mathbf{PSPACE}$ | `ComplexityTheory.SpaceHierarchy.l_strict_subset_pspace` |
