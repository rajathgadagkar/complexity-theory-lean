# Sipser–Spielman Expander Codes (Linear-Time Decodable Codes)

## Historical Context

In 1996, **Michael Sipser** and **Daniel A. Spielman** published *"Expander Codes"* (IEEE Transactions on Information Theory 42(6), 1710–1722), constructing the first family of asymptotically good error-correcting codes with **linear-time decoding**! By taking the parity-check matrix to be the biadjacency matrix of a $(c, d)$-regular bipartite expander graph, Sipser and Spielman showed that any small set $S$ of corrupted variable nodes has many **unique neighbors** in the check set $R$ — forcing both linear minimum distance and strict syndrome-weight decrease under a simple greedy bit-flipping decoder.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.SipserSpielman`), we formalize the complete combinatorial distance and decoding proof from first principles:

1. **Unique-Neighbor Expansion Lemma (`unique_neighbor_expansion`)**:
   For any neighborhood $N_S = \Gamma(S)$ where each check $r \in N_S$ has $\mathrm{deg}_S(r) \ge 1$ and $\sum_{r \in N_S} \mathrm{deg}_S(r) \le c \cdot s$, the unique neighbors $U = \{r \in N_S : \mathrm{deg}_S(r) = 1\}$ satisfy:
   $$2 |N_S| \le c \cdot s + |U|.$$
   In particular, $|\Gamma(S)| > \frac{c}{2} s \implies |U| > 0$, and $|\Gamma(S)| > \frac{3}{4} c s \implies |U| > \frac{c}{2} s$.

2. **Linear Minimum Distance (`expander_code_min_distance`)**:
   Whenever $c \cdot s < 2 |N_S|$, there exists $r \in N_S$ with $\mathrm{deg}_S(r) \bmod 2 \neq 0$, so no nonempty codeword can have support size $s$ in the expansion regime.

3. **Majority-Unsatisfied Variable & Bit-Flip Convergence (`exists_majority_unsat_var`, `flip_strictly_decreases_syndrome`, `sipser_spielman_decoding`)**:
   - Whenever $c \cdot |S| < 2 \sum_{v \in S} \mathrm{unsatDeg}(v)$, some error variable $v^* \in S$ has strictly more than $c / 2$ unsatisfied neighbors.
   - Flipping $v^*$ yields new syndrome weight $\mathrm{syndrome} - u + (c - u) < \mathrm{syndrome}$.
   - Consequently, the bit-flipping decoder reaches `syndrome T = 0` in at most `syndrome 0 ≤ c * |S₀|` steps (linear time!).

## Proof Structure

1. **Unique Neighbors**: Pointwise bound $2 \le \mathrm{deg}_S(r) + \mathbf{1}_{\mathrm{deg}_S(r) = 1}$ summed over $N_S$ yields `unique_neighbor_expansion` (`[propext, Quot.sound]`).
2. **Decoding Convergence**: Pigeonhole on `unsatDeg` + `omega` arithmetic on `syndrome - u + (c - u) < syndrome` + induction on initial syndrome bound `k` proves termination in $\le k$ flips.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/66-sipser-spielman-expander-codes/Theorem.lean` (exit code 0, zero warnings).
