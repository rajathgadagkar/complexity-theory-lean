# Blum's Speedup Theorem

## Historical Context

In 1967, **Manuel Blum** published *"A Machine-Independent Theory of the Complexity of Recursive Functions"* (Journal of the ACM 14(2), 322–336 — work cited in his 1995 Turing Award). Formulating the two machine-independent **Blum complexity axioms**, Blum proved one of the most startling phenomena in computability and complexity theory: for *any* arbitrarily fast-growing computable speedup function $r : \mathbb{N} \to \mathbb{N}$ (e.g., $r(k) = 2^k$ or $2^{2^k}$), there exists a computable $\{0, 1\}$-valued function $f$ with **no optimal program** — every program $i$ computing $f$ in cost $\Phi_i(n)$ can be beaten by another program $j$ computing $f$ with $r(\Phi_j(n)) < \Phi_i(n)$ for all sufficiently large $n$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.BlumSpeedup`), we formalize the priority-cancellation diagonalization core of Blum's Speedup Theorem from first principles:

1. **Speedup Tower (`speedupTower`, `H`, `H_speedup_step`)**:
   Define `speedupTower r 0 = 1`, `speedupTower r (d + 1) = r (speedupTower r d) + 1`, and $H(r, i, n) = \mathrm{speedupTower}(r, n - i)$. Then for every $i < n$,
   $$r(H(r, i + 1, n)) < H(r, i, n).$$

2. **Priority Cancellation & Unique Cancellation (`canceledBefore`, `canceledAt`, `blumDiag`, `blum_cancel_at_most_once`)**:
   At stage $n$, cancel the smallest uncanceled machine $i \le n$ whose cost satisfies $\Phi_i(n) \le H(r, i, n)$, and set $\mathrm{blumDiag}(n) = \neg\,\mathrm{eval}(i, n)$ (or `false` if none). Every machine is canceled at most once (`blum_cancel_at_most_once`), and no machine computing `blumDiag` is ever canceled (`computes_never_canceled`).

3. **Diagonalization Lower Bound (`blum_diag_lower_bound`)**:
   If machine $i$ computes `blumDiag sys r`, then after all smaller cancelable machines $j < i$ have been canceled, $\Phi_i(n) > H(r, i, n)$ for all sufficiently large $n$.

4. **Blum's Speedup Theorem (`blum_speedup_theorem`)**:
   Given any monotonic speedup function $r$ and the family `prog k` of prefix-hardcoded diagonalizers (each computing `blumDiag` within cost $H(r, k + 1, n)$ a.e.), for EVERY program $i$ computing `blumDiag` there exists a program $j = \mathrm{prog}(i)$ computing `blumDiag` such that
   $$r(\Phi_j(n)) < \Phi_i(n) \quad \text{for all sufficiently large } n.$$

## Proof Structure

1. **Cancellation Invariants**: Monotonicity of `canceledBefore` proves `blum_cancel_at_most_once`, and induction on $i$ proves `exists_after_smaller_cancels` (finitely many cancellations below $i$).
2. **Lower Bound**: If $\Phi_i(n) \le H(r, i, n)$ after stage $\max(N_0, i)$, then `i` is a valid candidate in `List.range (n + 1)` and `find?` must return some $j \le i$ (contradicting either `computes_never_canceled` for $j = i$ or `hN₀` for $j < i$).
3. **Speedup**: Chaining $r(\Phi_j(n)) \le r(H(r, i + 1, n)) < H(r, i, n) < \Phi_i(n)$ proves `blum_speedup_theorem`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/52-blum-speedup-theorem/Theorem.lean` (exit code 0, zero warnings).
