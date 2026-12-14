# Proof of Theorem 195: Büchi–Elgot–Trakhtenbrot Core (DFA Acceptance Defined in Existential MSO Logic)

## 1. Theorem Statements

We formalize DFAs, MSO logic over finite word positions, and an explicit syntactic translation `dfaToEMSO`, proving syntactic Existential MSO membership (`dfaToEMSO_is_emso`) and exact semantic equivalence (`buchi_elgot_trakhtenbrot_dfa_to_emso`: `M.accepts w = true <-> evalMSO w fo so (dfaToEMSO M)`).

## 2. Proof Architecture

- The EMSO sentence existentially quantifies `q` monadic state-partition sets `X_0, ..., X_{q-1}` and enforces covering, disjointness, start state at `0`, transition consistency along `y = x + 1`, and acceptance at `|w|`; induction along `0..|w|` proves uniqueness of the run.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
