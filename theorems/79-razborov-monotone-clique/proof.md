# Razborov's Monotone Circuit Lower Bound for CLIQUE

## Historical Context

In 1985, **Alexander A. Razborov** proved the first super-polynomial circuit lower bound for an explicit $\mathbf{NP}$-complete problem, showing that monotone Boolean circuits computing $k$-$\mathrm{CLIQUE}$ on $n$-vertex graphs require super-polynomial size. In 1987, **Noga Alon and Ravi B. Boppana** strengthened and streamlined Razborov's approximation method to establish the tight $n^{\Omega(\sqrt{k})}$ lower bound.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.RazborovMonotoneClique`), we formalize monotone circuits over graph edge indicators (`MonoCirc`), clique-indicator approximators (`Approx`), sunflower plucking (`SunflowerIn`, `PluckSteps`), and gate-by-gate approximation (`ApproxTree`), and prove:

1. **Coloring Obstruction (`coloringGraph_no_clique`)**:
   Every $(k-1)$-coloring graph `coloringGraph χ` contains no $k$-clique.

2. **Plucking Error Asymmetry (`pluckSteps_no_false_neg`, `pluckSteps_false_pos_implies_error`)**:
   Sunflower plucking introduces **zero** false negatives on any graph, and introduces a false positive on `G` only if some plucked sunflower core evaluates to `true` while all its petals evaluate to `false`.

3. **Gate-by-Gate Error Accumulation (`approx_false_neg_implies_trunc`, `approx_false_pos_implies_pluck`)**:
   On any $k$-clique graph `cliqueGraph K`, a false negative in `ApproxTree p ℓ C A` can arise **only** from an `andG` gate discarding a pair `(S₁, S₂)` with `ℓ < (normCliqueSet (unionDedup S₁ S₂)).length`. On any graph `G`, a false positive can arise **only** from a `PluckError` at an `andG` or `orG` gate.

4. **Monotone CLIQUE Lower Bound (`razborov_monotone_clique_lower_bound`)**:
   If `posCliques` is a family of $k$-cliques and `negColorings` is a family of $(k-1)$-colorings with at most `posErr` truncation false negatives, `negErr` plucking false positives, and `finalPosCap` positive cliques accepted by a non-trivial final approximator (`[] ∉ A`), then either `posCliques.length ≤ posErr + finalPosCap` or `negColorings.length ≤ negErr`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/79-razborov-monotone-clique/Theorem.lean` (exit code 0, zero warnings).
