# Theorem 1: Undecidability of the Halting Problem (Turing–Cantor Diagonalization)

## Historical Context

In 1928, David Hilbert and Wilhelm Ackermann posed the *Entscheidungsproblem* ("decision problem"): does there exist a mechanical procedure that, given any statement in first-order logic, decides in finite time whether it is universally valid? In 1936, **Alan Turing** answered this question in the negative in his landmark paper *"On Computable Numbers, with an Application to the Entscheidungsproblem"* (*Proceedings of the London Mathematical Society*, Series 2, Vol. 42, 1936–37, pp. 230–265), independently confirming Alonzo Church's contemporaneous result using the $\lambda$-calculus.

To formalize what "mechanical procedure" means, Turing introduced the abstract machine that now bears his name, observed that machine descriptions can themselves be encoded as finite strings ("code is data"), constructed a **Universal Turing Machine**, and transplanted **Georg Cantor's 1891 diagonal argument** from set theory to computation. In 1944, **Emil Post** (*"Recursively enumerable sets of positive integers and their decision problems"*, *Bull. AMS* 50:284–316) established the tight duality between decidability (recursive sets) and recognizability (recursively enumerable sets), showing that a language is decidable if and only if both it and its complement are recognizable—immediately yielding the first natural example of a non-recognizable language, $\overline{\mathrm{HALT}}$.

The diagonalization skeleton introduced here is the progenitor of virtually all unconditional separation results in complexity theory, including the deterministic time and space hierarchy theorems (Hartmanis–Stearns 1965) and Ladner's delayed diagonalization (1975).

---

## Theorem Statements

1. **Cantor's Diagonal Theorem (`cantor_no_surjection`):** For any type $\alpha$, no function $f : \alpha \to (\alpha \to \mathrm{Bool})$ is surjective.
2. **Turing's Theorem (`halting_undecidable`):** In any computability model supporting injective pairing $\lfloor \alpha, x \rfloor$, universal evaluation, and effective diagonalization, the Halting Language
   $$\mathrm{HALT} = \{\lfloor \alpha, x \rfloor : M_\alpha(x) \text{ halts}\}$$
   is **not decidable**.
3. **Post's Theorem (`decidable_iff_recognizable_and_co_recognizable`):** A language $L$ is decidable if and only if both $L$ and its complement $\overline{L}$ are Turing-recognizable.
4. **Non-Recognizability of $\overline{\mathrm{HALT}}$ (`halt_compl_not_recognizable`):** Since $\mathrm{HALT}$ is Turing-recognizable (via universal simulation), $\overline{\mathrm{HALT}}$ is not Turing-recognizable; consequently, $\mathrm{Decidable} \subsetneq \mathrm{Recognizable}$.

---

## Proof Overview

### 1. Undecidability of $\mathrm{HALT}$
Suppose toward a contradiction that some decider $H$ decides $\mathrm{HALT}$: on every input $\lfloor \alpha, x \rfloor$, $H$ halts with output `true` if $M_\alpha(x)$ halts and `false` otherwise. Construct the diagonal machine $D = M_\beta$ which, on input $\alpha$, runs $H(\lfloor \alpha, \alpha \rfloor)$:
- If $H$ outputs `true`, $D(\alpha)$ loops forever (`none`).
- If $H$ outputs `false`, $D(\alpha)$ halts and outputs `true` (`some true`).

Evaluating $D$ on its own description $\beta$:
- If $M_\beta(\beta)$ halts, then $\lfloor \beta, \beta \rfloor \in \mathrm{HALT}$, so $H(\lfloor \beta, \beta \rfloor) = \mathrm{true}$, forcing $M_\beta(\beta)$ to diverge—contradiction.
- If $M_\beta(\beta)$ diverges, then by injectivity of pairing $\lfloor \beta, \beta \rfloor \notin \mathrm{HALT}$, so $H(\lfloor \beta, \beta \rfloor) = \mathrm{false}$, forcing $M_\beta(\beta)$ to halt—contradiction.

### 2. Post's Theorem & $\overline{\mathrm{HALT}}$
- **($\Rightarrow$)** Every decider is immediately a recognizer; negating a decider's output yields a decider (hence recognizer) for $\overline{L}$.
- **($\Leftarrow$)** Given recognizers $m_1$ for $L$ and $m_2$ for $\overline{L}$, dovetail their executions in parallel on input $x$. Since $x \in L$ or $x \in \overline{L}$ (and never both), exactly one recognizer accepts, so the dovetailed machine halts on every input with the exact membership bit.
- Combining Post's Theorem with `halting_undecidable` immediately shows that $\overline{\mathrm{HALT}}$ cannot be recognizable.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Cantor's Diagonal Theorem | `ComplexityTheory.Halting.cantor_no_surjection` |
| Decidable $\Rightarrow$ Recognizable | `ComplexityTheory.Halting.decidable_implies_recognizable` |
| Decidable Closed Under Complement | `ComplexityTheory.Halting.decidable_compl` |
| Post's Theorem | `ComplexityTheory.Halting.decidable_iff_recognizable_and_co_recognizable` |
| Undecidability of $\mathrm{HALT}$ | `ComplexityTheory.Halting.halting_undecidable` |
| $\overline{\mathrm{HALT}}$ Not Recognizable | `ComplexityTheory.Halting.halt_compl_not_recognizable` |
