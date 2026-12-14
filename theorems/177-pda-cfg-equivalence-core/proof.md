# Proof of Theorem 177: Pushdown Automata (PDA) ↔ Context-Free Grammar Equivalence Core

## 1. Theorem Statements

We formalize empty-stack Pushdown Automata and the canonical single-state CFG-to-PDA simulation (`cfgToPDA`), proving both soundness (`cfg_to_pda_sound`: every leftmost CFG derivation is simulated by an accepting PDA run) and completeness (`cfg_to_pda_complete`: every accepting PDA run extracts a valid CFG derivation), yielding the exact equivalence `cfg_pda_equivalence`.

## 2. Proof Architecture

- The single-state PDA pushes right-hand sides on nonterminal tops and matches input symbols on terminal tops; mutual induction on derivation steps and stack-emptying runs establishes bidirectional simulation.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
