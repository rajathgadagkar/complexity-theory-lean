# Set Disjointness Communication Lower Bound ($\mathrm{DISJ}_n$)

## Historical Context

Set Disjointness $\mathrm{DISJ}_n(x, y) = \neg\exists i\,(x_i \land y_i)$ is the canonical hard problem in two-party communication complexity. Its deterministic $\Omega(n)$ lower bound follows from a $2^n$-element fooling set, and its randomized/distributional $\Omega(n)$ lower bound (Kalyanasundaram–Schnitger 1992, Razborov 1992) rests on the rectangle corruption averaging lemma.

## Proof Walkthrough

1. **Rectangle Property & $2^n$ Fooling Set (`protocol_rectangle`, `disj_fooling_set`)**:
   - Every transcript of a deterministic protocol defines a combinatorial rectangle.
   - The $2^n$ complementary pairs $(x, \neg x)$ satisfy $\mathrm{DISJ}_n(x, \neg x) = \mathrm{true}$, while for any $x \neq x'$, at least one cross-pair $(x, \neg x')$ or $(x', \neg x)$ has a common 1-bit.

2. **Deterministic Lower Bound (`disj_det_comm_lower_bound`)**:
   - All $2^n$ pairs $(x, \neg x)$ must receive distinct transcripts, forcing $2^n \le |\mathrm{allTranscripts}(P)| \le 2^{\mathrm{depth}(P)}$, hence $n \le \mathrm{depth}(P)$.

3. **Rectangle Corruption Averaging Lemma (`corruption_averaging_lemma`)**:
   - For any nonempty list of $L$ accepting rectangles with $\sum \mu_1(R) \ge W_1$ and $\sum \mu_0(R) \le W_0$ and any penalty $C \ge 0$, there exists a rectangle $R$ with $L(\mu_1(R) - C\mu_0(R)) \ge W_1 - C W_0$.

## Lean 4 Formalization Mapping

- `disj`, `compVec`, `Protocol`, `Protocol.transcript`, `protocol_rectangle`.
- `disj_fooling_set`, `disj_det_comm_lower_bound`, `corruption_averaging_lemma`.
