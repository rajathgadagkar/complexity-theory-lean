# Berman–Hartmanis Padding Lemma & Isomorphism Theorem (1977)

## Historical Context

Leonard Berman and Juris Hartmanis (1977) proved that any two languages $A, B$ reducing to each other via length-increasing, polynomial-time invertible reductions are **polynomial-time isomorphic** ($p$-isomorphic), and conjectured that all $\mathbf{NP}$-complete languages are $p$-isomorphic. Their **Padding Lemma** shows that every paddable $\mathbf{NP}$-complete language (including $\mathrm{SAT}$, $\mathrm{CLIQUE}$, and $\mathrm{3COL}$) admits such reductions.

## Proof Walkthrough

1. **Effective Cantor–Bernstein (`berman_hartmanis_isomorphism`)**:
   - Given length-increasing, invertible reductions $F : A \le B$ and $G : B \le A$, trace the alternating ancestor chain $x \leftarrow G^{-1}(x) \leftarrow F^{-1}(G^{-1}(x)) \leftarrow \cdots$.
   - Because $F$ and $G$ strictly increase `size`, the chain terminates in at most `size x + 1` steps (`originInA_fuel_indep`).
   - Mapping $x \mapsto F(x)$ when the chain originates in $A$ (`inAOrigin F G x = true`) and $x \mapsto G^{-1}(x)$ when it originates in $B$ produces an explicit bijection `bhMap` with inverse `bhInv` (`bhInv_bhMap`, `bhMap_bhInv`) reducing $A$ to $B$ (`bhMap_reduces`).

2. **Padding Lemma (`paddable_yields_lenIncInv`)**:
   - Given any many-one reduction $r : A \le B$ into a paddable language $B$, $x \mapsto \mathrm{pad}(r(x), x)$ is strictly length-increasing and invertible via `unpad1`/`unpad2`.

## Lean 4 Formalization Mapping

- `LenIncInv`, `originInA`, `inAOrigin`, `originInA_fuel_indep`, `inAOrigin_gf`.
- `bhMap`, `bhInv`, `bhMap_reduces`, `bhInv_bhMap`, `bhMap_bhInv`, `berman_hartmanis_isomorphism`.
- `Paddable`, `paddable_yields_lenIncInv`.
