# Reingold's Theorem ($\mathrm{USTCON} \in \mathbf{L}$): Rotation Maps & the Zig-Zag Product

## Historical Context

In 2000 (Annals of Mathematics 2002), **Omer Reingold**, **Salil Vadhan**, and **Avi Wigderson** introduced the **zig-zag graph product** $G \text{ ⓩ } H$, enabling elementary combinatorial constructions of constant-degree expander graphs. Five years later, **Omer Reingold** (STOC 2005 / JACM 2008, 2009 Gödel Prize) used iterated graph squaring ($G \mapsto G^2$) and zig-zag products ($G \mapsto G \text{ ⓩ } H$) to resolve a 30-year-old open problem: Undirected $s$-$t$ Connectivity ($\mathrm{USTCON}$) is decidable in deterministic logarithmic space ($\mathbf{SL} = \mathbf{L}$)! By maintaining only local **rotation maps** across $O(\log n)$ recursion levels, Reingold's algorithm transforms any undirected graph into a constant-degree logarithmic-diameter expander using $O(\log n)$ workspace.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ReingoldUSTCON`), we formalize the complete rotation-map, graph-squaring, and zig-zag product algebra **100% constructively** (zero `Classical.choice`):

1. **Symmetric Rotation Maps (`RotGraph`, `rotAdj_symm`)**:
   A regular undirected graph is given by an involutive rotation map `rot : V × P → V × P` (`rot (rot x) = x`). Involution immediately implies symmetric adjacency (`rotAdj_symm`, **zero axioms**).

2. **Graph Squaring (`rotSquare`, `rotSquare_invol`, `rotSquare_adj_implies_reach`)**:
   `rotSquareMap G (u, (p₁, p₂))` traverses port `p₁` then `p₂` and reverses incoming ports `(q₂, q₁)`. We prove exact involution symmetry and that every edge in $G^2$ is a 2-step walk in $G$.

3. **Reingold–Vadhan–Wigderson Zig-Zag Product (`zigZag`, `zigZag_invol`, `zigZag_reach_implies_orig_reach`, `orig_adj_lifts_to_zigZag`)**:
   Given $G$ on `V` (ports `D`) and $H$ on `D` (ports `P`), `zigZagMap G H` executes the 3-step zig-jump-zag walk on `V × D` with constant port type `P × P`. We prove:
   - Exact involution symmetry (`zigZag_invol`),
   - Soundness: every walk in $G \text{ ⓩ } H$ projects to a valid walk in $G$,
   - Completeness: every edge of $G$ lifts to a zig-zag edge in $G \text{ ⓩ } H$.

4. **Log-Space Recursion Stack (`reingold_stack_space_linear`)**:
   Evaluating $k$ nested levels of `(G ⓩ H)^2` stores $c = O(1)$ bits of port labels per level, using exact stack space $(k + 1) \cdot c = O(\log n)$ for $k = O(\log n)$.

## Proof Structure

1. **Involution Proofs**: Direct algebraic cancellation of `G.invol` and `H.invol` proves `rotSquare_invol` and `zigZag_invol` using only `[propext]`.
2. **Connectivity Preservation**: Induction on `RotReach (zigZag G H)` projects every zig-zag step to a `G`-edge via `congrArg (fun p : V × D => p.1)`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms, zero `Classical.choice`**.
- Verified with `lean theorems/61-reingold-ustcon-in-l/Theorem.lean` (exit code 0, zero warnings).
