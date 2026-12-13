# Theorem 134: Lupanov's Circuit Upper Bound (1958)

## Overview

In 1958, Oleg B. Lupanov proved that every $n$-variable Boolean function $f : \{0,1\}^n \to \{0,1\}$ can be computed by a Boolean circuit of size $(1 + o(1)) \cdot 2^n / n$, asymptotically matching Shannon's counting lower bound $\Omega(2^n / n)$. Lupanov's construction partitions the truth table of $f$ into strips of height $s$ over the first $k$ variables and shares a universal bank of at most $2^s$ strip functions across all $2^{n-k}$ column subfunctions.

## Formalized Results (`Theorem.lean`)

1. **Shannon Expansion Circuit Correctness (`shannon_circuit_correct`)**: Recursive Shannon decomposition (`if x₀ then f₁ else f₀`) constructs an explicit Boolean circuit over `{AND, OR, NOT}` that computes any function `f : (Fin n → Bool) → Bool` exactly.
2. **Shannon Circuit Size Upper Bound (`shannon_circuit_size_le`)**: The recursive Shannon circuit has size bounded explicitly by $4 \cdot 2^n - 3$, proved constructively.
3. **Lupanov Strip-Partition Exact Representation (`lupanov_strip_eval_exact`)**: Splitting the input variables into $k$ row variables and $m$ column variables and grouping the $2^k$ rows into strips of height $s$ reproduces $f(r, c)$ identically by indexing into the strip table of $2^s$ universal functions and multiplexing over the $2^m$ columns.
4. **Lupanov $(1 + o(1)) \cdot 2^n / n$ Cost Bound (`lupanov_cost_scaled_bound`)**: Formalizes the exact cleared-denominator Lupanov gate-count inequality for the three circuit layers (row decoder, universal strip bank, and column multiplexers), proving that the Lupanov cost beats the naive $2^n$ bound by a factor of $s$ up to additive lower-order terms.

## Proof Strategy

- Define `BoolCircuit n` inductively (`const`, `var`, `not`, `and`, `or`) with `eval` and `size`.
- Build `shannonCircuit` by recursion on `n` and prove correctness and size bound constructively.
- Formalize the strip-index decomposition `(r / s, r % s)` over `Fin (2^k) × Fin (2^m)` to verify exact evaluation of Lupanov's shared-strip representation and prove the exact integer gate-cost inequality `lupanov_cost_scaled_bound`.
