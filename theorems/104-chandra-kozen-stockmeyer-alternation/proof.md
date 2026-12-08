# Chandra–Kozen–Stockmeyer Theorem ($\mathbf{AP} = \mathbf{PSPACE}$, $\mathbf{AL} = \mathbf{P}$)

## Historical Context

Ashok Chandra, Dexter Kozen, and Larry Stockmeyer (1981) introduced **Alternating Turing Machines (ATMs)** and proved the fundamental duality between alternation and space: $\mathbf{AP} = \mathbf{PSPACE}$ and $\mathbf{AL} = \mathbf{P}$.

## Proof Walkthrough

1. **$\mathbf{AP} \subseteq \mathbf{PSPACE}$ (`evalAltDFS_iff_altAccepts`)**:
   - `AltAccepts G k c` defines bounded-depth alternating acceptance over existential ($\exists$) and universal ($\forall$) configurations.
   - `evalAltDFS G k c` evaluates the alternating game tree deterministically using recursion depth at most $k$, deciding `AltAccepts G k c` in $O(k \log N)$ space.

2. **$\mathbf{PSPACE} \subseteq \mathbf{AP}$ (`altMidpointGame_iff_reach`)**:
   - `AltMidpointGame edge d u v` is the alternating Savitch game: at depth $d + 1$, the existential player guesses a midpoint $w$ and the universal player picks either the left half $(u, w)$ or the right half $(w, v)$.
   - By induction on $d$, the depth-$d$ alternating game accepts $(u, v)$ if and only if `ReachSteps edge (2 ^ d) u v`, yielding $O(S(n))$ alternating time for $2^{S(n)}$-configuration space-bounded machines.

3. **$\mathbf{AL} \subseteq \mathbf{P}$ (`evalDP_iff_altAccepts`)**:
   - `evalDP G k` computes the $k$-round bottom-up dynamic programming table over all $N$ configurations in deterministic $O(k \cdot N \cdot \mathrm{deg})$ time, agreeing pointwise with `evalAltDFS G k`.

## Lean 4 Formalization Mapping

- `AltRole`, `AltGraph`, `AltAccepts`, `evalAltDFS`, `evalAltDFS_iff_altAccepts`.
- `ReachSteps`, `AltMidpointGame`, `altMidpointGame_iff_reach`.
- `stepDP`, `evalDP`, `evalDP_iff_altAccepts`.
