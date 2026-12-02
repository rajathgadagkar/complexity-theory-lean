# The Nondeterministic Time Hierarchy Theorem (Žák's Lazy Diagonalization)

## Historical Context

In 1965, Juris Hartmanis and Richard E. Stearns established the Deterministic Time Hierarchy Theorem by direct diagonalization: a universal machine simulates machine $M_i$ on input $i$ for $T_1(|i|)$ steps and flips the answer. For **nondeterministic** Turing machines, however, direct diagonalization breaks down completely because $\mathbf{NTIME}(T)$ is not known to be closed under complementation ($\mathbf{NP} \stackrel{?}{=} \mathbf{coNP}$).

The first separation of nondeterministic time classes was proved by **Stephen A. Cook** (1973, *"A Hierarchy for Nondeterministic Time Complexity"*, JCSS 7(4), 343–353) via translational padding, separating $\mathbf{NTIME}(n^a) \subsetneq \mathbf{NTIME}(n^b)$ for real $1 \le a < b$. **Joel I. Seiferas, Michael J. Fischer, and Albert R. Meyer** (1978, JACM 25(1), 146–167) tightened this to $\mathbf{NTIME}(T_1(n)) \subsetneq \mathbf{NTIME}(T_2(n))$ whenever $T_1(n + 1) = o(T_2(n))$. Finally, **Stanislav Žák** (1983, *"A Turing Machine Time Hierarchy"*, Theoretical Computer Science 26(3), 327–333) gave the celebrated, extraordinarily clean **lazy diagonalization** proof that avoids complementation by shifting inputs across exponentially long intervals and performing a single deterministic brute-force flip at the right endpoint.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.NTimeHierarchy`), we formalize Žák's lazy diagonalization proof from first principles:

1. **Bounded Nondeterministic Model & Deterministic Search (`NTMSystem`, `NAccepts`, `searchWitness_decides_naccepts`)**:
   Machine $m$ nondeterministically accepts input $x$ within budget $t$ iff $\exists w < 2^t,\; \mathrm{verify}(m, x, t, w) = \mathrm{true}$. We construct an explicit deterministic bounded search `searchWitness` that decides `NAccepts sys m x t` in $2^t$ queries.

2. **Žák's Interval Contradiction (`zak_interval_contradiction`)**:
   On any interval $[b, e]$ with $b < e$, if a diagonal predicate $D$ satisfies
   - $D(x) \iff M(x + 1)$ for all $b \le x < e$ (nondeterministic shift — zero negation!), and
   - $D(e) \iff \neg M(b)$ (deterministic brute-force complementation at the exponentially larger right endpoint $e$),
   then $D$ cannot agree with $M$ on all $x \in [b, e]$.

3. **Disjoint Block Schedule & Universal Lazy Diagonalizer (`ZakSchedule`, `zakLang_in_ntime`, `zakLang_not_in_ntime`)**:
   Partitioning $\mathbb{N}$ into disjoint blocks $[b_m, e_m]$ with $2^{T_1(b_m)} \le T_2(e_m)$ yields a language `zakLang` that has an explicit $T_2$-time nondeterministic verifier (`HasNTMVerifier T₂`) yet disagrees with every $T_1$-time machine $m$ (`¬ InNTIME sys T₁`).

4. **General & Polynomial Nondeterministic Time Hierarchy (`ntime_hierarchy_general`, `ntime_hierarchy_poly`)**:
   - **General**: Whenever $\forall n,\; T_1(n + 1) \le T_2(n)$ and $T_2$ is unbounded, there exists $L$ with `HasNTMVerifier T₂ L ∧ ¬ InNTIME sys T₁ L`.
   - **Polynomial**: For all integers $1 \le a < b$, there exists $L$ verifiable in $\mathbf{NTIME}((n + 2^a)^b)$ (asymptotically $\mathbf{NTIME}(n^b)$) that is not in $\mathbf{NTIME}((n + 2^a)^a)$ (asymptotically $\mathbf{NTIME}(n^a)$).

## Proof Structure

1. **Interval Chain**: Assuming $D$ agrees with $M$ on $[b, e]$, induction on $d \le e - b$ propagates $M(b) \iff M(b + 1) \iff \dots \iff M(e)$, which contradicts $M(e) \iff D(e) \iff \neg M(b)$.
2. **Computable Block Lookup**: `findBlock S x` locates the unique block $m \le x$ containing $x$ (proven sound and complete in `findBlock_eq_some_iff`).
3. **Verifier Construction**: `zakVerifier` uses `sys.verify m (x + 1)` with witness bound $2^{T_1(x+1)} \le 2^{T_2(x)}$ for $x \in [b_m, e_m)$, and `!(searchWitness (2 ^ T₁ (b m)) ...)` at $x = e_m$ (where $2^{T_1(b_m)} \le T_2(e_m)$).
4. **Polynomial Instantiation**: Since $(n + 1 + 2^a)^a \le (2(n + 2^a))^a = 2^a(n + 2^a)^a \le (n + 2^a)^{a + 1} \le (n + 2^a)^b$, `ntime_hierarchy_general` immediately separates $\mathbf{NTIME}(n^a)$ from $\mathbf{NTIME}(n^b)$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/45-nondeterministic-time-hierarchy/Theorem.lean` (exit code 0, zero warnings).
