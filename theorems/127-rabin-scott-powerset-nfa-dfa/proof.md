# Rabin–Scott Powerset Construction & $2^k$ State Blowup Lower Bound (1959)

## Historical Context

Michael O. Rabin and Dana Scott (1959) introduced nondeterministic finite automata (NFAs) and proved that every $n$-state NFA can be determinized into an equivalent $2^n$-state DFA via the powerset (subset) construction — and that this exponential blowup is tight.

## Proof Walkthrough

1. **Powerset Construction (`rabin_scott_powerset_equiv`)**:
   - Given an $n$-state NFA $M$, construct `powersetDFA M` with state space $\mathrm{Fin}\ n \to \mathrm{Bool}$ (cardinality $2^n$).
   - By induction on $w$, prove `(powersetDFA M).run S w q = true ↔ ∃ p, S p = true ∧ M.Reach p w q`, immediately yielding `(powersetDFA M).Accepts w ↔ M.Accepts w`.

2. **Tight $(k+1)$-State NFA vs. $2^k$-State DFA Lower Bound (`kthNFA_accepts_iff`, `nfa_to_dfa_exponential_lower_bound`)**:
   - Define $L_k = \{w \in \{0,1\}^* : \text{the } k\text{-th symbol from the end is } 1\}$.
   - Construct an explicit $(k+1)$-state NFA `kthNFA k` recognizing $L_k$.
   - Show that all $2^k$ binary strings of length $k$ are pairwise Myhill–Nerode distinguishable by suffixes $0^i$ ($0 \le i < k$). By injectivity into $\mathrm{Fin}\ m$, any equivalent DFA must have $m \ge 2^k$.

## Lean 4 Formalization Mapping

- `NFA`, `DFA`, `powersetDFA`, `kthFromEnd`, `kthNFA`, `bitWord`.
- `rabin_scott_powerset_equiv`, `kthNFA_accepts_iff`, `nfa_to_dfa_exponential_lower_bound`.
