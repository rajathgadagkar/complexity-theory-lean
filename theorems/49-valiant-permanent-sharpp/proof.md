# Valiant's Theorem: Permanent, Cycle Covers & Gadget Counting Reductions

## Historical Context

In 1979, **Leslie G. Valiant** published *"The Complexity of Computing the Permanent"* (Theoretical Computer Science 8(2), 189–201), introducing the counting complexity class $\sharp\mathbf{P}$ and proving one of the most astonishing results in all of theoretical computer science: although the determinant $\det(A) = \sum_{\sigma \in S_n} \mathrm{sgn}(\sigma) \prod_i A_{i, \sigma(i)}$ is computable in polynomial time (and even $\mathbf{NC}^2$), dropping the minus signs produces the **permanent** $\mathrm{perm}(A) = \sum_{\sigma \in S_n} \prod_i A_{i, \sigma(i)}$, which is **$\sharp\mathbf{P}$-complete** — even for $\{0, 1\}$-matrices! Because the permanent of a $\{0, 1\}$-matrix counts perfect matchings in a bipartite graph (and cycle covers in a directed graph), Valiant's theorem showed that counting solutions can be wildly harder than deciding existence.

**Amir Ben-Dor** and **Shai Halevi** (1993) later simplified the reduction from $\sharp\mathrm{3SAT}$ to integer and $\{0, 1\}$-permanent using small constant-size integer **XOR gadgets** whose internal cycle-cover weights cancel to $0$ on invalid boundary states and equal a uniform constant $4$ on valid states.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ValiantPermanent`), we formalize the algebraic and combinatorial core of Valiant's theorem completely constructively (zero `Classical.choice`):

1. **Permutation Enumeration (`allPerms_length`)**:
   `allPerms n` enumerates all $n!$ permutations of `[0, ..., n - 1]` with `(allPerms n).length = fact n`.

2. **Permanent = Exact Number of Cycle Covers / Perfect Matchings (`perm_zero_one_eq_count`)**:
   For any $\{0, 1\}$-graph `E : Nat → Nat → Bool`,
   $$\mathrm{perm}(n, \mathrm{adjMatrix}\,E) = \bigl|\{\sigma \in S_n : \mathrm{isCycleCover}\,E\,\sigma\}\bigr|.$$

3. **Valiant's 4-Vertex XOR Gadget Exact Cancellation (`valiant_xor_gadget_00`, `valiant_xor_gadget_11`, `valiant_xor_gadget_10`, `valiant_xor_gadget_01`, `valiant_xor_gadget_spec`)**:
   For Valiant's 4-vertex integer gadget matrix
   $$X = \begin{pmatrix} 0 & 1 & -1 & -1 \\ 1 & -1 & 1 & 1 \\ 0 & 1 & 1 & 2 \\ 0 & 1 & 3 & 0 \end{pmatrix},$$
   pure kernel reduction (`rfl`, **zero axioms**) proves all four boundary states:
   - State $(0, 0)$ (neither external edge used): $\mathrm{perm}(X_{00}) = 0$.
   - State $(1, 1)$ (both external edges used): $\mathrm{perm}(X_{11}) = 0$.
   - State $(1, 0)$ (left external edge only): $\mathrm{perm}(X_{10}) = 4$.
   - State $(0, 1)$ (right external edge only): $\mathrm{perm}(X_{01}) = 4$.

4. **Valiant's $\sharp\mathrm{3SAT} \le_p \mathrm{PERM}$ Counting Reduction (`valiant_counting_reduction`)**:
   Whenever a gadgetized graph's permanent decomposes over truth assignments so that every satisfying assignment contributes uniform weight $C$ (e.g., $4^m$ from $m$ XOR gadgets) and every falsifying assignment cancels to $0$, the total permanent equals $C \cdot \sharp\mathrm{SAT}$.

## Proof Structure

1. **Permutation Induction**: `insertEverywhere` and `listPerms` build $S_n$ explicitly and prove `allPerms_length` by induction on list length.
2. **Cycle Cover Identity**: `permTerm_adj_eq` shows each permutation contributes $1$ iff every edge `(i, σ[i])` is present in `E`, and $0$ otherwise.
3. **Kernel Verification of Valiant's XOR Gadget**: Evaluating `perm` on the $4\times 4$, $3\times 3$, and $2\times 2$ submatrices directly in the Lean kernel proves `valiant_xor_gadget_spec` with **zero axioms**.
4. **Counting Reduction**: Induction on the assignment list proves `valiant_counting_reduction`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/49-valiant-permanent-sharpp/Theorem.lean` (exit code 0, zero warnings).
