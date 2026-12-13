# Kleene's Theorem (DFA $\leftrightarrow$ Regular Expressions, 1956)

## Historical Context

Stephen Cole Kleene (1956) proved the foundational equivalence of formal language theory: a language over a finite alphabet is accepted by a finite automaton if and only if it is denoted by a regular expression.

## Proof Walkthrough

1. **DFA $\to$ Regular Expression (`kleeneRegex_iff`, `kleene_dfa_to_regex`)**:
   - Define `PathThrough M k i j w` to mean running DFA `M` from state `i` on `w` ends at `j` with all strict intermediate states having index $< k$.
   - Build `kleeneRegex M alph k i j` by dynamic programming on $k$:
     - Base case $k = 0$: union of single-character transitions from $i$ to $j$ (plus $\varepsilon$ if $i = j$).
     - Inductive step $k \to k + 1$: $R(i, j, k) \cup R(i, k, k) \cdot R(k, k, k)^* \cdot R(k, j, k)$.
   - Prove exact equivalence by strong induction on `visitsK M k i w` (number of intermediate visits to state $k$). Taking the union over all accepting states at $k = n$ yields an equivalent regular expression.

2. **Regular Expression $\to$ Finite $\varepsilon$-NFA (`kleene_regex_to_enfa`)**:
   - Thompson's structural construction builds an $\varepsilon$-NFA with a unique accepting state (having no outgoing transitions and distinct from the start state) for each constructor (`empty`, `eps`, `char`, `union`, `concat`, `star`), preserving exact language recognition.

## Lean 4 Formalization Mapping

- `Regex`, `Regex.Matches`, `DFA`, `PathThrough`, `kleeneRegex`, `ENFA`, `ENFA.Run`.
- `kleeneRegex_iff`, `kleene_dfa_to_regex`, `kleene_regex_to_enfa`.
