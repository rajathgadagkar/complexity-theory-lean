# The Borodin–Trakhtenbrot Gap Theorem

## Historical Context

In 1964, **Boris A. Trakhtenbrot** (and independently **Allan Borodin** in 1972, *"Computational Complexity and the Existence of Complexity Gaps"*, JACM 19(1), 158–174) proved the **Gap Theorem**, demonstrating why *time-constructibility* (and *space-constructibility*) is indispensable in the Time and Space Hierarchy Theorems (Theorems 07, 08, and 45). Without constructibility, for *any* arbitrarily fast-growing blowup function $g : \mathbb{N} \to \mathbb{N}$ (such as $2^k$, $2^{2^k}$, or Ackermann's function), there exists a total time bound $t(n)$ such that **no machine has halting time strictly between $t(n)$ and $g(t(n))$ on sufficiently large inputs**, causing $\mathbf{DTIME}(t(n)) = \mathbf{DTIME}(g(t(n)))$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.GapTheorem`), we formalize the complete Borodin–Trakhtenbrot Gap Theorem from first principles:

1. **Disjoint Iterated Blowup Intervals (`gapCand`, `gapCand_disjoint`)**:
   Define $c_0 = 1$ and $c_{r + 1} = g(c_r) + 1$. Whenever $\forall k,\; k \le g(k)$, the half-open intervals $(c_r, g(c_r)]$ are strictly ordered and pairwise disjoint: $r_1 < r_2 \implies g(c_{r_1}) < c_{r_2}$.

2. **Finite Pigeonhole Principle (`pigeonhole_nat`) & Empty Gap Interval (`exists_empty_gap_interval`)**:
   For any input $n$, there are only $n$ machines $i < n$ and $n + 1$ pairwise-disjoint intervals $(c_r, g(c_r)]$ ($r \le n$). By Pigeonhole, at least one $r \le n$ contains NO halting time `sys.steps i n` of any machine $i < n$.

3. **Computable Gap Bound (`findGapIdx`, `gapTime`) & Gap Property (`borodin_trakhtenbrot_gap`)**:
   Searching $r \in \{0, \dots, n\}$ yields `gapTime sys g n` such that for every machine $i$ and every input $n > i$, if machine $i$ halts on $n$ within $g(\mathrm{gapTime}(n))$ steps, then it already halts within $\mathrm{gapTime}(n)$ steps.

4. **Complexity Gap Collapse (`dtime_gap_collapse`)**:
   For every blowup $g$ with $\forall k,\; k \le g(k)$ and every language $L : \mathbb{N} \to \mathrm{Bool}$,
   $$\mathbf{DTIME}(\mathrm{gapTime}(g)) = \mathbf{DTIME}(g \circ \mathrm{gapTime}(g)).$$

## Proof Structure

1. **Interval Disjointness**: Induction on $r_2$ proves `gapCand_disjoint` using only `[propext, Quot.sound]`.
2. **Pigeonhole**: Induction on $m$ proves `pigeonhole_nat`; contradiction + `gapCand_disjoint` yields `exists_empty_gap_interval`.
3. **Collapse**: `findGapIdx_spec` guarantees the returned index is empty for all $i < n$; setting threshold $\max(N, i + 1)$ proves `dtime_gap_collapse`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/51-borodin-trakhtenbrot-gap-theorem/Theorem.lean` (exit code 0, zero warnings).
