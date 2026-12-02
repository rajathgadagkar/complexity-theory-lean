# The Pumping Lemma (Regular & Context-Free) and Ogden's Lemma

## Historical Context

The **Regular Pumping Lemma** (Rabin–Scott 1959) and **Context-Free Pumping Lemma** (Bar-Hillel, Perles, Shamir 1961) are the classical necessary conditions for regular and context-free languages. In 1968, William F. Ogden strengthened the context-free pumping lemma to **Ogden's Lemma**, allowing arbitrary *marked* positions in a string so that pumping must affect at least one marked position—enabling proofs of inherent ambiguity and non-context-freeness where the standard pumping lemma fails.

## Proof Walkthrough

1. **Regular Pumping Lemma (`regular_pumping_lemma`)**:
   For an $n$-state DFA $M$ accepting $w$ with $|w| \ge n$, the $n + 1$ states visited on prefixes of length $0, \dots, n$ must repeat by the Pigeonhole Principle (`pigeonhole_fin`). Splitting $w = x y z$ between the first repeated pair gives $|y| \ge 1$, $|xy| \le n$, and $M$ accepting $x y^k z$ for all $k \ge 0$.

2. **Ogden's Lemma (`cfg_ogden_lemma`)**:
   Given a Chomsky Normal Form grammar $G$ with $N$ nonterminals and a marked parse tree $t$ with at least $2^{N+1}$ marked leaves:
   - `find_minimal_heavy` locates a minimal heavy subtree $t_0$ with $2^{N+1} \le \mathrm{markedCount}(t_0) < 2^{N+2}$.
   - `exists_branch_chain` constructs a chain of $N$ branch nodes (`BranchChain G N A₀`) inside $t_0$ whose contexts each contain at least one marked leaf on the off-path side.
   - Applying `pigeonhole_fin` to the $N + 1$ nonterminals along the chain yields a repeated nonterminal $B$, splitting $t.\mathrm{yield} = u v w' x y$ with marked positions in $v x$ and $w'$, at most $2^{N+2} - 1$ marked positions in $v w' x$, and $u v^k w' x^k y \in L(G)$ for all $k \ge 0$.

3. **CFG Pumping Lemma (`cfg_pumping_lemma`)**:
   Obtained as a direct corollary of `cfg_ogden_lemma` by marking every leaf of the parse tree.

## Lean 4 Formalization Mapping

- `DFA`, `pigeonhole_fin`, `regular_pumping_lemma`: DFA prefix-state pigeonhole and regular pumping.
- `CNF`, `ParseTree`, `TreeCtx`, `find_minimal_heavy`, `BranchChain`, `exists_branch_chain`, `cfg_ogden_lemma`: Marked parse trees, branch chains, and Ogden's Lemma.
- `cfg_pumping_lemma`: Bar-Hillel–Perles–Shamir CFG pumping corollary.
