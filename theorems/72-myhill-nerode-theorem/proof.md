# The Myhill–Nerode Theorem (Exact Characterization of Regular Languages)

## Historical Context

In 1957–1958, **John Myhill** and **Anil Nerode** proved the fundamental structural characterization of regular languages: a language $L \subseteq \Sigma^*$ is recognized by a Deterministic Finite Automaton (DFA) **if and only if** the Nerode indistinguishability relation
$$u \equiv_L v \iff \forall w \in \Sigma^*,\; (u w \in L \leftrightarrow v w \in L)$$
has **finite index**, and the number of states in the minimal DFA for $L$ equals the exact index of $\equiv_L$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.MyhillNerode`), we formalize both directions of the Myhill–Nerode Theorem and its canonical non-regularity application:

1. **Nerode Equivalence & Right Congruence (`NerodeEq`, `nerodeEq_append_right`)**:
   $\equiv_L$ is an equivalence relation and a right congruence ($u \equiv_L v \implies ua \equiv_L va$).

2. **Minimal DFA Lower Bound (`myhill_nerode_lower_bound`)**:
   If an $n$-state `DFA Alpha n` recognizes $L$, then any list `ws` of pairwise Nerode-inequivalent words satisfies `ws.length ≤ n`.

3. **Canonical Quotient DFA Construction (`nerode_finite_index_implies_dfa`)**:
   Given any finite list `reps : List (List Alpha)` of Nerode representatives covering all words, there exists a `DFA Alpha reps.length` recognizing $L$.

4. **Application: $\{0^k 1^k\}$ is Not Regular (`anbn_not_regular`)**:
   For every $n \in \mathbb{N}$, no $n$-state DFA recognizes `anbn = {0^k 1^k | k ∈ Nat}`.

## Proof Structure

1. **Pigeonhole on `Fin n` (`fin_nodup_length_le`)**: Proved by induction on $n$, projecting duplicate-free lists in `Fin (n + 1)` onto `Fin n` via `pmap` after filtering out the top element $n$.
2. **Lower Bound**: Any two words reaching the same DFA state are Nerode-equivalent (`dfa_same_state_implies_nerode`); hence pairwise inequivalent words map to distinct states, bounding `ws.length ≤ n`.
3. **Quotient DFA**: Define transitions `step i a := repIdx (reps[i] ++ [a])` and acceptance `accept i := L reps[i]`, then prove `NerodeEq L reps[M.run q w] (reps[q] ++ w)` by induction on `w`.
4. **Non-Regularity of $\{0^k 1^k\}$**: The $n + 1$ prefixes `0^0, ..., 0^n` are separated pairwise by suffixes `1^i`, contradicting `ws.length ≤ n`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/72-myhill-nerode-theorem/Theorem.lean` (exit code 0, zero warnings).
