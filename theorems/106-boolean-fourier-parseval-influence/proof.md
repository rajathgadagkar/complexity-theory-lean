# Fourier Analysis on the Boolean Cube: Parseval, Plancherel & Total Influence

## Historical Context

Fourier analysis on the Boolean hypercube $\{0, 1\}^n$ via the Walsh–Hadamard basis $\{\chi_S\}_{S \subseteq [n]}$ underpins modern circuit complexity, hardness amplification, property testing, and learning theory.

## Proof Walkthrough

1. **Walsh–Hadamard Orthogonality (`walsh_orthogonality`)**:
   - By induction on $n$ splitting `allVecs (n + 1)` into `consVec false` and `consVec true`, $\sum_x \chi_S(x)\chi_T(x) = 2^n$ if $S = T$ and $0$ otherwise.

2. **Plancherel & Parseval (`plancherel_identity`, `parseval_identity`, `parseval_boolean`)**:
   - Expanding $\sum_S \mathrm{fhat}(f, S) \mathrm{fhat}(g, S)$, swapping sums, and collapsing via `walsh_orthogonality` and `sumL_delta` gives
     $$\sum_S \mathrm{fhat}(f, S)\,\mathrm{fhat}(g, S) = 2^n \sum_x f(x)g(x).$$
   - Setting $g = f$ yields Parseval's identity, and when $f(x)^2 = 1$ everywhere, $\sum_S \mathrm{fhat}(f, S)^2 = (2^n)^2$.

3. **Coordinate & Total Influence Identities (`coord_influence_fourier`, `total_influence_fourier`)**:
   - Applying Parseval to $D_i f(x) = f(x) - f(x \oplus e_i)$ and reindexing by the involution `flipCoord i` gives $\mathrm{fhat}(D_i f, S) = 2\,\mathrm{fhat}(f, S)$ if $i \in S$ and $0$ otherwise.
   - Summing over all $i \in \mathrm{Fin}\ n$ yields the exact cleared-denominator total influence identity:
     $$2^n \sum_{i < n} \sum_x \bigl(f(x) - f(x \oplus e_i)\bigr)^2 = 4 \sum_S |S|\,\mathrm{fhat}(f, S)^2.$$

## Lean 4 Formalization Mapping

- `allVecs`, `chi`, `weight`, `flipCoord`, `fhat`.
- `walsh_orthogonality`, `plancherel_identity`, `parseval_identity`, `parseval_boolean`, `coord_influence_fourier`, `total_influence_fourier`.
