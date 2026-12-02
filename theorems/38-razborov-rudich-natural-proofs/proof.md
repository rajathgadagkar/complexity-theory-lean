# The Razborov–Rudich Natural Proofs Barrier

## Historical Context

After the spectacular circuit lower bounds of the 1980s ($\mathrm{PARITY} \notin \mathbf{AC}^0$ via Håstad's Switching Lemma and Razborov–Smolensky polynomials, monotone lower bounds for $\mathrm{CLIQUE}$), progress on general circuit lower bounds ($\mathbf{NP} \not\subseteq \mathbf{P/poly}$) stalled completely. In 1994/1997, **Alexander A. Razborov and Steven Rudich** (2007 Gödel Prize) explained why: every known lower-bound proof isolates a **natural combinatorial property** $\mathcal{C}$ of Boolean functions that is simultaneously **constructive** (decidable in time $\mathrm{poly}(2^n)$ from the truth table), **large** (satisfied by a non-negligible fraction $\delta \ge 2^{-O(n)}$ of all Boolean functions), and **useful** (false on every function computable by small circuits).

Razborov and Rudich proved that if strong pseudorandom generators exist—and hence **Goldreich–Goldwasser–Micali (GGM, 1986)** pseudorandom function families exist inside $\mathbf{P/poly}$ (or even $\mathbf{TC}^0$)—then **no natural proof can prove super-polynomial circuit lower bounds against $\mathbf{P/poly}$**: any such natural property directly distinguishes the PRF family from truly random functions with advantage $\ge \delta$, breaking the underlying PRG via a hybrid walk! Together with Baker–Gill–Solovay relativization (Theorem 14) and Aaronson–Wigderson algebrization, Natural Proofs forms the fundamental barrier trilogy of modern complexity theory.

## Mathematical Statements

Let $N = 2^n$ be the truth-table length and `allBits N` the list of all $2^N$ Boolean truth tables. A `NaturalProperty N InCircuitClass` is a Boolean predicate `prop : List Bool → Bool` with largeness $\delta = \mathrm{largeNum}/\mathrm{largeDen}$ (`largeNum * 2^N ≤ largeDen * countP (allBits N) prop`) and usefulness (`InCircuitClass f → prop f = false`).

1. **Natural Properties Break PRFs (`natural_property_breaks_prf`)**:
   If a finite PRF family `prf : Seed → List Bool` is computable inside `InCircuitClass`, then `prop` accepts `0` PRF truth tables and distinguishes `prf` from uniform random truth tables with advantage at least $\mathrm{largeNum}/\mathrm{largeDen}$.
2. **Exact Hybrid-Walk Triangle Inequality (`hybrid_triangle_inequality`, `exists_hybrid_gap`)**:
   For any $m + 1$ hybrid acceptance counts `acc : Nat → Nat` ($m \ge 1$),
   $$|\mathrm{acc}(0) - \mathrm{acc}(m)| \le \sum_{i=0}^{m-1} |\mathrm{acc}(i) - \mathrm{acc}(i + 1)|,$$
   and there exists an adjacent hybrid index $i < m$ with $|\mathrm{acc}(0) - \mathrm{acc}(m)| \le m \cdot |\mathrm{acc}(i) - \mathrm{acc}(i + 1)|$.
3. **Razborov–Rudich Natural Proofs Barrier (`razborov_rudich_barrier`)**:
   If `P` is a $\delta$-large natural property useful against a circuit class containing a PRF family connected to uniform random functions by $m$ PRG hybrids (as in GGM, `ggmEval`), then some adjacent hybrid step $i < m$ is distinguished with advantage at least $\delta / m$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- **100% constructive**: zero `Classical.choice` across all 4 exported theorems (`[propext, Quot.sound]`).
