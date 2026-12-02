# Counting Complexity: Closure of $\sharp\mathbf{P}$, $\mathbf{PP} = \mathbf{coPP}$, and $\mathbf{PP} \subseteq \mathbf{PSPACE}$

## Historical Context

In 1977, **John Gill** (*"Computational Complexity of Probabilistic Turing Machines"*, SIAM J. Comput. 6(4), 675–695) introduced the class $\mathbf{PP}$ (probabilistic polynomial time with unbounded error, i.e., strict majority acceptance) and proved both $\mathbf{PP} = \mathbf{coPP}$ and $\mathbf{PP} \subseteq \mathbf{PSPACE}$. Two years later, **Leslie G. Valiant** (1979, Theorem 49) introduced the counting class $\sharp\mathbf{P}$, whose closure under addition and multiplication underpins the Counting Hierarchy and Toda's Theorem (Theorem 36).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.CountingClasses`), we formalize the foundational closure and inclusion theorems for $\sharp\mathbf{P}$ and $\mathbf{PP}$ from first principles:

1. **Exact Closure of $\sharp\mathbf{P}$ under Addition & Multiplication (`sharpp_closed_add`, `sharpp_closed_mul`)**:
   - Disjoint-union verifier `sumVerifier V₁ V₂` on `sumDom D₁ D₂` has exact accepting count `countAcc D₁ V₁ + countAcc D₂ V₂`.
   - Cartesian-product verifier `prodVerifier V₁ V₂` on `prodDom D₁ D₂` has exact accepting count `countAcc D₁ V₁ * countAcc D₂ V₂`.

2. **Closure of $\mathbf{PP}$ under Complement (`pp_strict_majority_complement`, `pp_closed_complement`)**:
   Appending a single dummy rejecting witness `none` to any even-sized witness space `D` of size `2 * M` yields an odd-sized domain `padOddDom D` of size `2 * M + 1` with **zero ties possible**, so flipping the verifier bit `V ↦ !V` decides the exact complement language by strict majority — proving $\mathbf{PP} = \mathbf{coPP}$!

3. **$\mathbf{PP} \subseteq \mathbf{PSPACE}$ via Streaming Witness Counter (`streamingCount_eq_countAcc`, `pp_streaming_decider_correct`)**:
   Iterating over witnesses `0, 1, ..., 2^m - 1` with a single `m`-bit integer accumulator `streamingCount` computes the exact accepting count `countAcc (List.range (2^m)) V` in $O(m)$ space and decides strict-majority $\mathbf{PP}$.

## Proof Structure

1. **$\sharp\mathbf{P}$ Closure**: List filter/append/flatMap algebra proves `sharpp_closed_add` (`[propext]` only) and `sharpp_closed_mul`.
2. **$\mathbf{PP} = \mathbf{coPP}$**: `countAcc_add_neg` partitions `D.length`; `pp_make_odd_domain` eliminates ties by adding `none` (`false`), yielding `pp_closed_complement`.
3. **$\mathbf{PP} \subseteq \mathbf{PSPACE}$**: Induction on `bound` proves `streamingCount_eq_countAcc` and `pp_streaming_decider_correct` using only `[propext]`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/62-toda-valiant-counting-classes/Theorem.lean` (exit code 0, zero warnings).
