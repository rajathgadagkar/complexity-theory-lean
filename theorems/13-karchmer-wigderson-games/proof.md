# Theorem 13: Karchmer–Wigderson Games (Circuit Depth Equals Communication Complexity)

## Historical Context

In 1988, **Mauricio Karchmer and Avi Wigderson** published *"Monotone circuits for connectivity require super-logarithmic depth"* (*Proc. 20th ACM STOC*, pp. 539–550; *SIAM Journal on Discrete Mathematics* 3(2):255–265, 1990), discovering one of the deepest dualities in theoretical computer science: **the minimum depth of a fan-in-2 De Morgan formula (equivalently, Boolean circuit) computing any Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is *identically equal* to the deterministic two-party communication complexity of a search game $\mathrm{KW}_f$!**

In the **Karchmer–Wigderson game** $\mathrm{KW}_f$, Alice receives an input $x \in f^{-1}(1)$, Bob receives an input $y \in f^{-1}(0)$, and they must communicate bits to agree on a coordinate $i \in \{1, \dots, n\}$ where $x_i \neq y_i$ (which always exists because $f(x) \neq f(y)$). This exact correspondence transformed circuit depth lower bounds into communication complexity—immediately yielding Karchmer and Wigderson's celebrated $\Omega(\log^2 n)$ monotone depth lower bound for $s$-$t$ connectivity (proving $\mathrm{STCON} \notin \text{monotone-}\mathbf{NC}^1$) and inspiring modern approaches to $\mathbf{NC}^1$ vs. $\mathbf{P}$.

---

## Theorem Statements

Let $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$ be any non-constant Boolean function ($\exists x,\; f(x) = \mathrm{true}$ and $\exists y,\; f(y) = \mathrm{false}$).

1. **Formula $\to$ Protocol (`formula_to_kwProtocol`):**
   Every De Morgan formula $F$ computing $f$ induces a deterministic KW communication protocol $P$ solving $\mathrm{KW}_f$ with $P.\mathrm{depth} \le F.\mathrm{depth}$ (in fact, $P.\mathrm{depth} = F.\mathrm{depth}$).
2. **Protocol $\to$ Formula (`kwProtocol_to_formula`):**
   Every deterministic KW protocol $P$ solving $\mathrm{KW}_f$ induces a De Morgan formula $F$ computing $f$ with $F.\mathrm{depth} \le P.\mathrm{depth}$.
3. **Exact Depth Equality (`karchmer_wigderson_theorem`):**
   For every $d \in \mathbb{N}$,
   $$\bigl(\exists F : \mathrm{DMFormula}\,n,\; \mathrm{ComputesFormula}\,F\,f \land F.\mathrm{depth} \le d\bigr) \;\iff\; \bigl(\exists P : \mathrm{KWProtocol}\,n,\; \mathrm{SolvesKW}\,P\,f \land P.\mathrm{depth} \le d\bigr).$$

---

## Proof Overview

- **Formula $\to$ Protocol:** Walk down the formula tree $F$ maintaining the invariant $F_{\text{cur}}(x) = \mathrm{true}$ and $F_{\text{cur}}(y) = \mathrm{false}$:
  - At an $\lor$-gate $l \lor r$, since $(l \lor r)(x) = \mathrm{true}$ and $(l \lor r)(y) = \mathrm{false}$, Alice sends 1 bit indicating whether $l(x) = \mathrm{true}$ (otherwise $r(x) = \mathrm{true}$), and they recurse on that child.
  - At an $\land$-gate $l \land r$, since $(l \land r)(x) = \mathrm{true}$ and $(l \land r)(y) = \mathrm{false}$, Bob sends 1 bit indicating whether $l(y) = \mathrm{false}$ (otherwise $r(y) = \mathrm{false}$), and they recurse on that child.
  - At a literal leaf $x_i$ or $\neg x_i$, the invariant forces $x_i \neq y_i$, so they output $i$.
- **Protocol $\to$ Formula:** By structural induction on $P$, prove `kwProtocol_to_separating_formula` for arbitrary nonempty subsets $A, B \subseteq \{0, 1\}^n$ on which $P$ solves the KW game:
  - **Leaf $i$:** Since $x_i \neq y_i$ for all $x \in A, y \in B$ and both sets are nonempty, all $x \in A$ share the same bit $b$ at coordinate $i$ and all $y \in B$ share $\neg b$; thus `pos i` (if $b = \mathrm{true}$) or `neg i` (if $b = \mathrm{false}$) separates $A$ from $B$ at depth $0$.
  - **Alice node:** Partitions $A = A_0 \cup A_1$. If both are nonempty, recursively build $F_0, F_1$ separating $(A_0, B)$ and $(A_1, B)$ and return $F_0 \lor F_1$ (depth $1 + \max(\mathrm{depth}\,F_0, \mathrm{depth}\,F_1)$). If one side is empty, bypass the gate directly without increasing depth.
  - **Bob node:** Dual construction partitioning $B = B_0 \cup B_1$ and returning $F_0 \land F_1$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Formula $\to$ KW Protocol | `ComplexityTheory.KarchmerWigderson.formula_to_kwProtocol` |
| KW Protocol $\to$ Formula | `ComplexityTheory.KarchmerWigderson.kwProtocol_to_formula` |
| Karchmer–Wigderson Theorem (Exact Equality) | `ComplexityTheory.KarchmerWigderson.karchmer_wigderson_theorem` |
