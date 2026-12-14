# Proof of Theorem 182: Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core)

## 1. Theorem Statements

We formalize capacitated flow networks, valid s-t flows, s-t cuts, and residual graphs, proving the Flow-Cut Conservation Identity (`flow_value_eq_net_cut`), Weak Duality (`flow_le_cut_capacity`), and the Ford–Fulkerson Augmenting-Path Min-Cut Theorem (`no_augmenting_path_implies_max_flow_eq_min_cut`: when `t` is unreachable from `s` in the residual graph, the reachable set `S` is a saturated min-cut with `flowValue = cutCapacity S`).

## 2. Proof Architecture

- Summing flow conservation over any s-t cut `S` cancels internal edges; when `t` is unreachable from `s` in the residual graph, every forward edge across `S` is saturated and every backward edge carries zero flow.
- All definitions and proofs are self-contained in [`Theorem.lean`](Theorem.lean) using pure Lean 4 (`leanprover/lean4:v4.36.0`) with zero external dependencies, zero Mathlib, and zero `sorry`.
