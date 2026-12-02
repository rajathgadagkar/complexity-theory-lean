# Exponential Quantum Query Separations: Deutsch–Jozsa & Simon's Algorithm

## Historical Context

In 1992, David Deutsch and Richard Jozsa introduced the first problem exhibiting an exponential separation between exact quantum query complexity ($1$ query) and deterministic classical query complexity ($\ge 2^{n-1} + 1$ queries). In 1994, Daniel R. Simon proved an exponential separation between bounded-error quantum query complexity ($O(n)$ queries) and *randomized* classical query complexity ($\Omega(2^{n/2})$ queries) for finding a hidden $\mathbb{F}_2$-period, directly inspiring Shor's factoring algorithm.

## Proof Walkthrough

1. **Deutsch–Jozsa Quantum Exactness (`deutsch_jozsa_quantum_exact`)**:
   The integer-scaled Walsh–Hadamard amplitude at $|0^n\rangle$ is $A_0(f) = \sum_{x \in \{0, 1\}^n} (-1)^{f(x)}$. If $f$ is constant, $|A_0(f)| = 2^n$ (measurement outcome $0^n$ occurs with probability $1$); if $f$ is balanced, positive and negative terms cancel, giving $A_0(f) = 0$ (outcome $0^n$ occurs with probability $0$).

2. **Deutsch–Jozsa Deterministic Lower Bound (`deutsch_jozsa_det_lower_bound`)**:
   Any deterministic decision tree $T$ of depth $\le 2^{n-1}$ queries at most $2^{n-1}$ inputs on the `const false` run, leaving at least $2^{n-1}$ unqueried inputs. Placing `true` on exactly $2^{n-1}$ of those unqueried inputs yields a balanced function $g$ on which $T$ outputs the exact same answer as on `const false`.

3. **Simon's Quantum Orthogonality (`simon_quantum_orthogonality`)**:
   Each 2-to-1 coset $\{x_0, x_0 \oplus s\}$ contributes $(-1)^{\langle y, x_0 \rangle} + (-1)^{\langle y, x_0 \oplus s \rangle}$ to outcome $|y\rangle$. By $\mathbb{F}_2$-linearity of the inner product (`f2Dot_xor_right`), any nonzero amplitude forces $\langle y, s \rangle = 0 \pmod 2$.

4. **Simon's Classical Collision Lower Bound (`simon_classical_lower_bound`)**:
   Any list of $q$ classical queries forms $q(q-1)/2$ pairwise XORs (`pairXors_length`). Whenever $q(q-1)/2 + 1 < 2^n$, a pigeonhole argument over `allVecs n` produces a nonzero period $s \neq 0$ avoiding every queried collision $x_i \oplus x_j$.

## Lean 4 Formalization Mapping

- `djZeroAmp`, `deutsch_jozsa_quantum_exact`: Exact Walsh–Hadamard amplitude characterization (constructive: `[propext, Quot.sound]`).
- `QTree`, `deutsch_jozsa_det_lower_bound`: Deterministic query lower bound $D(\mathrm{DJ}_n) \ge 2^{n-1} + 1$.
- `f2Dot_xor_right`, `simon_quantum_orthogonality`: Coset interference cancellation (`[propext]` only).
- `pairXors`, `pairXors_length`, `simon_classical_lower_bound`: $\Omega(2^{n/2})$ classical collision lower bound.
