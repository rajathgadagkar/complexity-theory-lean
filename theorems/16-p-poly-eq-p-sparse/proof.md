# Proof Walkthrough & History — Theorem 16: $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$

## Historical Context

A language $S \subseteq \{0, 1\}^*$ is **sparse** if $|S \cap \{0, 1\}^n| \le p(n)$ for some polynomial $p$. In the late 1970s, Albert Meyer (reported by Berman and Hartmanis, 1977) established a fundamental bridge between non-uniform circuit complexity and uniform oracle computation:
$$\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}},$$
i.e., a language is decidable by polynomial-size circuits (equivalently, polynomial-time Turing machines with polynomial-length advice) if and only if it is polynomial-time Turing reducible to some sparse language. This equivalence underpins Mahaney's Theorem (1982) and Karp–Lipton's collapse theorem (1980).

## Proof Architecture

1. **Direction 1 — Advice to Sparse Oracle (`adviceOracle_isSparse`, `reconstructAdvice_eq`):**
   - Encode pairs $(n, k)$ uniquely as `encodePair n k = 0^n 1 0^k` (of length $n + 1 + k$), with exact left-inverse `decodePair`.
   - Define `adviceOracle a`:
     - `false :: encodePair n i` belongs to the oracle iff bit $i$ of $a_n$ is `true`.
     - `true :: encodePair n len` belongs to the oracle iff $\mathrm{len} = |a_n|$.
   - **Linear Sparsity:** Every accepting string of length $m$ is uniquely determined by its leading tag bit $b \in \{0, 1\}$ and $n < m$ (since $k = m - 2 - n$), so $|S \cap \{0, 1\}^m| \le 2m \le m^2 + 2$.
   - **Exact Reconstruction:** Given any upper bound $L \ge |a_n|$, `findAdviceLen` recovers $|a_n|$ and `reconstructAdvice` recovers $a_n$ bit-for-bit via polynomial-length queries.
2. **Direction 2 — Sparse Oracle to Polynomial Advice (`mem_sparseTable_iff`, `sparseTable_length_le`, `decodeTable_encodeTable`, `encodeTable_sparseTable_poly_bound`, `eval_eq_eval_sparseTable`):**
   - Given a $c$-sparse oracle $S$ and query-length bound $B(n) = n^d + d$, `sparseTable S B` collects all strings in $S$ of length $\le B$.
   - Its cardinality is at most $(B + 1)(B^c + c)$.
   - Using the prefix-free bitstring encoding `encodeEntry` (`0 ↦ 00`, `1 ↦ 01`, end `↦ 11`), `encodeTable (sparseTable S B)` serializes the entire table into a single advice bitstring of length $\le (B + 1)(B^c + c)(2B + 2) \le n^e + e$ with exact round-trip decoding `decodeTable (encodeTable T) = T`.
   - Any oracle decision tree with max query length $\le B$ evaluates identically under $S$ and under membership lookup in `sparseTable S B`.
3. **Class Equivalence (`p_poly_iff_p_sparse`):**
   - Combines both directions into `InPPoly C L ↔ InPSparse C L`.

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Advice oracle is linearly sparse ($\le 2m$) | `adviceOracle_sliceCount_le`, `adviceOracle_isSparse` |
| Exact advice reconstruction from sparse oracle | `reconstructAdvice_eq` |
| Sparse table membership & cardinality bound | `mem_sparseTable_iff`, `sparseTable_length_le` |
| Prefix-free table serialization & polynomial bit-length | `decodeTable_encodeTable`, `encodeTable_sparseTable_poly_bound` |
| Exact oracle-tree simulation | `eval_eq_eval_sparseTable` |
| Full equivalence $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$ | `p_poly_iff_p_sparse` |
