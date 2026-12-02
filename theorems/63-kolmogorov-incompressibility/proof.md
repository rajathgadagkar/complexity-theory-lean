# Kolmogorov Complexity & the Incompressibility Method

## Historical Context

In 1965, **Andrey N. Kolmogorov** (building on **Ray J. Solomonoff**, 1964, and alongside **Gregory J. Chaitin**, 1966) defined the descriptive complexity $K_U(x)$ of a finite binary string $x$ as the length of the shortest program $p$ that causes a universal Turing machine $U$ to output $x$. Because there are strictly fewer than $2^m$ binary programs of length $< m$, at least one string of length $n \ge m$ must be incompressible ($K_U(x) \ge m$). Over the following decades, **Wolfgang Paul**, **Joel Seiferas**, **Janos Simon**, **Ming Li**, and **Paul Vitányi** turned this simple counting fact into the **Incompressibility Method** — proving clean lower bounds across Turing machine time ($\Omega(n^2)$ for single-tape $\mathrm{PALINDROMES}$), graph theory, and communication complexity without probabilistic averaging.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.KolmogorovIncompressibility`), we formalize Kolmogorov complexity and the Incompressibility Method from first principles:

1. **Kolmogorov Counting Bound (`kolmogorov_counting_bound`)**:
   For ANY decompressor $U : \mathrm{List\ Bool} \to \mathrm{Option\ (List\ Bool)}$ and any $m \in \mathbb{N}$, every duplicate-free list $C$ of $m$-compressible strings satisfies $|C| \le 2^m - 1$.

2. **Existence of Incompressible Strings (`exists_incompressible`)**:
   For ANY decompressor $U$ and any $m \le n$, there exists a string $x \in \{0, 1\}^n$ that is NOT $m$-compressible ($K_U(x) \ge m$).

3. **Incompressibility Under Injections (`incompressible_image_lower_bound`)**:
   If $\mathrm{enc}$ is invertible on $\{0, 1\}^n$ via a decoder $\mathrm{dec}$, then there exists $x \in \{0, 1\}^n$ with $|\mathrm{enc}(x)| \ge n$.

4. **Single-Tape TM Crossing-Sequence $\Omega(n^2)$ Lower Bound for $\mathrm{PALINDROMES}$ (`palindrome_time_omega_n_sq`)**:
   If a single-tape Turing machine's crossing sequence `crossSeq i x` at every cut $i < n$ in the middle $0^n$ block of $x \Vert 0^n \Vert x^R$ uniquely determines $x$ via `U (tag i ++ crossSeq i x) = some x` with $|\mathrm{tag}(i)| \le c_{\log}$, then for an incompressible $x^* \in \{0, 1\}^n$:
   $$\sum_{i = 0}^{n - 1} |\mathrm{crossSeq}(i, x^*)| \ge n (n - c_{\log}) = \Omega(n^2).$$

## Proof Structure

1. **Program Enumeration**: `allProgsLt m` enumerates all $\sum_{k < m} 2^k = 2^m - 1$ binary programs of length $< m$; `nodup_covered_by_option_le` bounds $|C| \le 2^m - 1$, forcing an incompressible string in `allVecs n` (length $2^n$).
2. **Palindrome Lower Bound**: Taking an incompressible $x^* \in \{0, 1\}^n$ ($K_U(x^*) \ge n$), every middle cut $i < n$ must satisfy $|\mathrm{tag}(i)| + |\mathrm{crossSeq}(i, x^*)| \ge n$, and summing over `List.range n` yields $n(n - c_{\log})$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/63-kolmogorov-incompressibility/Theorem.lean` (exit code 0, zero warnings).
