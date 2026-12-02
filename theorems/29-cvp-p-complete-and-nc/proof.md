# $\mathrm{CVP}$ is $\mathbf{P}$-Complete and the Class $\mathbf{NC}$

## Historical Context

In 1975, Richard E. Ladner (*"The Circuit Value Problem is Log Space Complete for P"*) proved that evaluating a Boolean circuit on a given input ($\mathrm{CVP}$) is $\mathbf{P}$-complete under log-space reductions. Because any deterministic polynomial-time computation unrolls into a layered acyclic circuit whose gates depend only on local predecessors, $\mathrm{CVP}$ captures inherently sequential computation: $\mathrm{CVP} \in \mathbf{NC}$ if and only if $\mathbf{P} = \mathbf{NC}$.

Soon after, Allan Borodin (1977, *"On Relating Time and Space to Size and Depth"*) proved that circuit depth directly bounds deterministic space ($\mathbf{NC}^k \subseteq \mathbf{DSPACE}(O(\log^k n))$), and Nicholas Pippenger (1979) formally introduced the parallel complexity hierarchy $\mathbf{NC} = \bigcup_{k \ge 1} \mathbf{NC}^k$ (Nick's Class), capturing problems solvable in polylogarithmic parallel time $O(\log^k n)$ with polynomially many processors.

## Formalized Statements

All definitions and proofs reside in [`Theorem.lean`](Theorem.lean) under namespace `ComplexityTheory.CVPAndNC`:

1. **$\mathrm{CVP}$ is $\mathbf{P}$-Hard (Deterministic Tableau-to-Circuit Construction)**:
   - `tableauCircuit_size_le`: Simulating $T$ deterministic local-window steps over tape width $W$ produces an explicit circuit `buildTableauCircuit W step T` of exact size $1 + W + 32 \cdot W \cdot T$.
   - `cvp_p_hard`: For every input $x : \mathrm{Fin}\,W \to \mathrm{Bool}$ and every cell $i : \mathrm{Fin}\,W$, evaluating `buildTableauCircuit W step T` on $x$ computes the exact final configuration `iterRow step T x i`.
2. **Borodin's Depth-to-Space Theorem ($\mathbf{NC}^k \subseteq \mathbf{DSPACE}(O(\log^k n))$)**:
   - `borodin_depth_to_space`: Every fan-in-2 tree circuit `C : TreeCircuit n` satisfies `C.evalSpace = C.depth + 1` (depends only on `[propext]`).
3. **Explicit $\mathbf{NC}^1$ Balanced Binary-Tree Circuits**:
   - `balancedOr_depth` & `balancedOr_correct`: $2^k$-way $\mathrm{OR}$ has exact depth $k = \log_2(2^k)$ and computes $\exists i,\; x_i = \mathrm{true}$.
   - `balancedParity_depth` & `balancedParity_correct`: $2^k$-way $\mathrm{PARITY}$ has exact depth $3k = O(\log N)$ over $\{\mathrm{NOT}, \mathrm{AND}, \mathrm{OR}\}$ and computes `parityVec k x`.

## Proof Walkthrough

### 1. Constant-Size Local Transition Gadgets (`appendMux`, `appendStep2`, `appendStepGadget`)
To translate any deterministic 3-cell Boolean transition rule `step : Bool → Bool → Bool → Bool` into gates over $\{\mathrm{CONST}, \mathrm{NOT}, \mathrm{AND}, \mathrm{OR}\}$, we build:
- A 4-gate multiplexer `appendMux C s t e` computing `(s ∧ t) ∨ (¬s ∧ e)` (`appendMux_eval`).
- A 14-gate 2-input lookup gadget `appendStep2` via 2 constants and 3 multiplexers (`appendStep2_eval`).
- A 32-gate 3-input lookup gadget `appendStepGadget` combining two `appendStep2` blocks with one final multiplexer (`appendStepGadget_eval`), while preserving all previously computed wire values (`appendStepGadget_prefix`).

### 2. Layered Tableau Unrolling (`buildRowAux`, `buildTableauCircuit`)
Row $0$ allocates a constant-`false` boundary pad at wire `0` followed by $W$ input gates at wires $1, \dots, W$. Each subsequent row $t + 1$ iterates `buildRowAux` across $k = 0, \dots, W - 1$, appending one 32-gate gadget per cell. Induction on $T$ proves exact gate count $1 + W + 32 W T$ and wire-by-wire agreement with `iterRow step T x`.

### 3. $\mathbf{NC}^1$ Trees and Borodin's Theorem
Recursive depth-first evaluation of `TreeCircuit` reuses stack space across the left and right children of binary gates (`max`), giving `C.evalSpace = C.depth + 1`. Balanced binary-tree circuits over $2^k$ inputs halve the input count at every level, achieving depth $k$ for $\mathrm{OR}$ and $3k$ for $\mathrm{PARITY}$.
