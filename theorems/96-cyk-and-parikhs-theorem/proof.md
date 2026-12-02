# The CYK Algorithm and Parikh's Theorem

## Historical Context

The **Cocke–Younger–Kasami (CYK) algorithm** (Cocke, Younger 1967, Kasami 1965) is the classical $O(n^3 |G|)$ dynamic-programming membership algorithm for context-free grammars in Chomsky Normal Form. **Parikh's Theorem** (Rohit Parikh, 1966) proves that the Parikh image (letter-count vector) of every context-free language over a finite alphabet is **semilinear**, and therefore coincides with the Parikh image of some regular language.

## Proof Walkthrough

1. **CYK Soundness & Completeness (`cykTable_iff_derives`, `cyk_decides`)**:
   - `cykTable G w` computes the dynamic-programming table over spans $(i, k)$ of length $k \ge 1$.
   - By strong induction on span length $k$, a nonterminal $A$ belongs to `cykTable G w i k` if and only if there is a CNF derivation tree rooted at $A$ whose yield equals the substring $w[i .. i+k)$.
   - Consequently, `cyk_decides` gives a sound and complete decision procedure for $w \in L(G)$ whenever $w \neq \varepsilon$.

2. **Parikh's Theorem — Semilinear Decomposition (`parikh_linear_pump_realizable`, `parikh_semilinear_decomp`)**:
   - Every parse tree decomposes into a **minimal core tree** (with nonterminal set $S$, height bounded by $|V|$) plus a multiset of **simple pump cycles** attached at nonterminals in $S$.
   - `parikh_linear_pump_realizable` proves that any linear combination of pump-cycle Parikh vectors can be spliced back into the core tree to yield a valid derivation tree with the exact summed Parikh vector.
   - `parikh_semilinear_decomp` proves that every CFG derivation tree's Parikh vector lies in the finite union of linear sets indexed by core nonterminal subsets $S \subseteq V$.

## Lean 4 Formalization Mapping

- `CNF`, `DerivesTree`, `cykTable`, `cykTable_iff_derives`, `cyk_decides`: CNF grammar, derivation trees, and CYK DP correctness.
- `ParikhVec`, `CoreTree`, `PumpCycle`, `parikh_linear_pump_realizable`, `parikh_semilinear_decomp`: Parikh image, core-tree / pump-cycle decomposition, and semilinearity.
