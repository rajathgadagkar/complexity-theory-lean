# Low-Degree Fourier Concentration & Junta Characterization

## Historical Context

Linial, Mansour, and Nisan (1993) and Ehud Friedgut (1998) established that Boolean functions with low total influence have their Fourier spectrum concentrated on low-degree characters and are well-approximated by **juntas** (functions depending on few coordinates).

## Proof Walkthrough

1. **Markov / LMN High-Degree Tail Bound (`markov_high_degree_tail`)**:
   - Since $\widehat{f}(S)^2 \ge 0$ for every character $S$,
     $$k \sum_{|S| \ge k} \mathrm{fhat}(f, S)^2 \le \sum_S |S| \cdot \mathrm{fhat}(f, S)^2,$$
     i.e., the Fourier weight above degree $k$ is at most $\mathbf{I}[f] / k$.

2. **Junta Fourier Support (`junta_fourier_support`)**:
   - If $f$ is a $J$-junta (invariant under flipping any coordinate $i$ with $J(i) = \mathrm{false}$), then reindexing the Fourier sum via `flipCoord i` flips $\chi_S(x)$ whenever $S(i) = \mathrm{true}$, yielding $\mathrm{fhat}(f, S) = -\mathrm{fhat}(f, S)$ and hence $\mathrm{fhat}(f, S) = 0$.

3. **Junta Spectrum Size (`junta_supportedMasks_length`)**:
   - By induction on $n$, the number of Fourier characters supported inside a $k$-junta $J$ is exactly $2^k$.

## Lean 4 Formalization Mapping

- `IsJunta`, `fhat`, `weight`, `markov_high_degree_tail`, `junta_fourier_support`, `supportedMasks`, `junta_supportedMasks_length`.
