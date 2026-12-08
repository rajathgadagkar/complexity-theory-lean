# PPAD End-of-the-Line & Sperner's Lemma Core (1928 / 1994)

## Historical Context

Emanuel Sperner (1928) proved that every properly colored triangulation of a simplex contains an odd number of pan-chromatic (rainbow) simplices, yielding an elementary combinatorial proof of Brouwer's Fixed-Point Theorem. Christos Papadimitriou (1994) abstracted this parity argument into the total search complexity class $\mathsf{PPAD}$, whose canonical complete problem is **End-of-the-Line**.

## Proof Walkthrough

1. **Directed Handshaking Lemma (`directed_handshaking`)**:
   - In any finite directed graph $G$ on $\mathrm{Fin}\ N$ defined by consistent `succ`/`pred` pointers, swapping the double sum of edge indicators shows $\sum_{v} \mathrm{outDeg}(v) = \sum_{v} \mathrm{inDeg}(v)$.

2. **PPAD End-of-the-Line (`ppad_end_of_the_line`)**:
   - If a vertex $v_0$ is unbalanced ($\mathrm{outDeg}(v_0) \ne \mathrm{inDeg}(v_0)$) and every other vertex $v \ne v_0$ were balanced, splitting $v_0$ out of the handshaking sum would force $\mathrm{outDeg}(v_0) = \mathrm{inDeg}(v_0)$, a contradiction. Hence a second unbalanced vertex $v_1 \ne v_0$ must exist.

3. **2D Sperner Door-Parity & Rainbow Existence (`sperner_triangle_door_parity`, `sperner_door_parity`, `sperner_rainbow_exists`)**:
   - Exhaustive case analysis over all $3^3 = 27$ vertex colorings of a triangle proves that a triangle has an odd number of $\{0,1\}$-doors if and only if it is rainbow ($\{0,1,2\}$).
   - Summing modulo $2$ over all triangles cancels every interior door (counted twice), giving $\sharp(\text{rainbow triangles}) \equiv \sharp(\text{boundary } \{0,1\}\text{-doors}) \pmod 2$. Whenever the boundary has an odd number of $\{0,1\}$-doors, at least one rainbow triangle exists.

## Lean 4 Formalization Mapping

- `PPADGraph`, `hasEdge`, `outDeg`, `inDeg`, `isUnbalanced`, `TriColors`, `isDoor`, `triDoors`, `isRainbow`.
- `directed_handshaking`, `ppad_end_of_the_line`, `sperner_triangle_door_parity`, `sperner_door_parity`, `sperner_rainbow_exists`.
