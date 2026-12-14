# Proof of Theorem 176: Context-Free Languages: Closure Properties & Chomsky Normal Form

## 1. Theorem Statements

We formalize context-free grammars and their derivation relations, proving closure of CFLs under union (`cfl_closure_union`), concatenation (`cfl_closure_concat`), and Kleene star (`cfl_closure_star`), together with the exact Chomsky Normal Form derivation-length identity (`cnf_derivation_length_exact`: every CNF derivation of a terminal word of length n >= 1 uses exactly 2n - 1 rule applications).

## 2. Proof Architecture

- Tagged disjoint-union nonterminal renaming separates grammars cleanly for union, concatenation, and star; structural induction on CNF parse trees gives the exact `2 * w.length - 1` rule count.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
