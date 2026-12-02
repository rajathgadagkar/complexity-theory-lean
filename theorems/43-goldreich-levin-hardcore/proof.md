# The Goldreich–Levin Hardcore Predicate Theorem

## Historical Context

In 1989, **Oded Goldreich** and **Leonid A. Levin** proved one of the foundational theorems of modern cryptography and complexity theory in their STOC 1989 paper *"A Hard-Core Predicate for All One-Way Functions"* (STOC 1989, pp. 25–32). Before Goldreich–Levin, it was known how to construct pseudorandom generators from *specific* algebraic one-way functions (such as RSA or discrete logarithm), but it remained open whether *every* one-way function hides a single unpredictable bit. Goldreich and Levin resolved this by proving that if $f$ is any one-way function, then the padded function $g(x, r) = (f(x), r)$ has a universal hardcore predicate: the inner product $\langle x, r \rangle \bmod 2$.

Their proof introduced **list decoding of the Hadamard code** via Fourier analysis over $\mathbb{F}_2^n$ (later reinterpreted by Kushilevitz and Mansour in 1993 as a learning algorithm for decision trees). Because any predictor $P(r)$ achieving advantage $\varepsilon$ at guessing $\langle x, r \rangle$ corresponds to a heavy Walsh–Hadamard coefficient $|\widehat{P}(x)| \ge \varepsilon \cdot 2^n$, Parseval's identity bounds the number of such heavy strings by $1/\varepsilon^2$, and a recursive prefix-pruning search recovers all heavy $x$ in $\mathrm{poly}(n, 1/\varepsilon)$ time.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.GoldreichLevin`), we formalize the exact integer Fourier-analytic core of the Goldreich–Levin theorem over $\mathbb{F}_2^n$ with zero external dependencies:

1. **Walsh–Hadamard Character Orthogonality (`char_orthogonality`)**:
   For $r_1, r_2 \in \{0, 1\}^n$,
   $$\sum_{x \in \{0, 1\}^n} (-1)^{\langle x, r_1 \rangle \oplus \langle x, r_2 \rangle} = \begin{cases} 2^n & \text{if } r_1 = r_2, \\ 0 & \text{otherwise.} \end{cases}$$

2. **Parseval's Identity (`parseval_hadamard`)**:
   For any Boolean predictor $P : \{0, 1\}^n \to \mathrm{Bool}$ and unnormalized Walsh–Hadamard transform $\widehat{P}(x) = \sum_{r \in \{0, 1\}^n} (-1)^{P(r) \oplus \langle x, r \rangle} \in \mathbb{Z}$,
   $$\sum_{x \in \{0, 1\}^n} |\widehat{P}(x)|^2 = 4^n.$$

3. **Goldreich–Levin List-Size Bound (`goldreich_levin_list_bound`)**:
   For any rational threshold $\varepsilon = \mathrm{num}/\mathrm{den}$, let $L_\varepsilon = \{x \in \{0, 1\}^n : \mathrm{num} \cdot 2^n \le \mathrm{den} \cdot |\widehat{P}(x)|\}$. Then
   $$|L_\varepsilon| \cdot \mathrm{num}^2 \le \mathrm{den}^2.$$

4. **Prefix-Splitting Fourier Mass & Tree-Pruning Width Bound (`prefixMass_split`, `sum_prefixMass_eq_parseval`, `gl_level_width_bound`)**:
   For any prefix $u \in \{0, 1\}^k$ ($k \le n$), define $\mathrm{prefixMass}(P, u) = \sum_{v \in \{0, 1\}^{n-k}} |\widehat{P}(u \Vert v)|^2$.
   - Exact splitting: $\mathrm{prefixMass}(P, u) = \mathrm{prefixMass}(P, u \Vert 0) + \mathrm{prefixMass}(P, u \Vert 1)$.
   - Parseval conservation across level $k$: $\sum_{u \in \{0, 1\}^k} \mathrm{prefixMass}(P, u) = 4^n$.
   - Level width bound: at every depth $k \le n$, the number of prefixes $u$ with $\mathrm{num}^2 \cdot 4^n \le \mathrm{den}^2 \cdot \mathrm{prefixMass}(P, u)$ is at most $(\mathrm{den}/\mathrm{num})^2$.

5. **Predictor Bias to Heavy List Membership (`fourierCoeff_eq_two_hits_sub`, `predictor_bias_implies_heavy`)**:
   If $P$ agrees with $r \mapsto \langle x, r \rangle$ on $h$ inputs out of $2^n$ with $(\mathrm{num} + \mathrm{den}) \cdot 2^n \le 2 \cdot \mathrm{den} \cdot h$ (i.e., agreement probability $\ge \frac{1}{2} + \frac{\varepsilon}{2}$), then $x \in L_\varepsilon$.

## Proof Structure

1. **Hypercube Enumeration & Integer Sums**: We enumerate $\{0, 1\}^n$ via `allVecs n` (length $2^n$, duplicate-free) and prove exact `Int` and `Nat` summation algebra (`sumInt_swap`, `sumInt_indicator`, `sumNat_le`).
2. **Orthogonality & Parseval**: Induction on $n$ proves `char_orthogonality`. Expanding $\sum_x \widehat{P}(x)^2$, swapping the triple sum, and collapsing the inner sum via `char_orthogonality` and `sumInt_indicator` yields `parseval_hadamard`.
3. **List Bound & Tree Pruning**: Pointwise squaring of the heavy-coefficient inequality and summation over `allVecs n` cancels $4^n > 0$ to prove `goldreich_levin_list_bound`. Concatenation conservation `sum_prefixMass_eq_parseval` yields the identical $(\mathrm{den}/\mathrm{num})^2$ width bound at every tree level $k \le n$, guaranteeing polynomial-time branch-and-bound recovery.
4. **Bias Inversion**: Expressing $\widehat{P}(x) + 2^n = 2 h$ converts predictor advantage directly into $|\widehat{P}(x)| \ge \varepsilon \cdot 2^n$, placing $x$ inside $L_\varepsilon$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/43-goldreich-levin-hardcore/Theorem.lean` (exit code 0, zero warnings).
