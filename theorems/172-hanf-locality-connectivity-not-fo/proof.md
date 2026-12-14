# Proof of Theorem 172: Ehrenfeucht–Fraïssé Games, Hanf Locality & Graph Connectivity ∉ FO

## 1. Theorem Statements

1. **Ehrenfeucht–Fraïssé Theorem (`ef_game_preserves_fo`)**: If Duplicator has an $r$-round winning strategy (`DupWin G₁ G₂ r ρ₁ ρ₂`), then `G₁` and `G₂` agree on every first-order formula $arphi$ of quantifier rank $\le r$.
2. **Cycle Connectivity Separation (`cycle_is_connected`, `disjoint_cycles_not_connected`)**: For every $m \ge 1$, the single cycle $C_{2m}$ is connected whereas the disjoint union $C_m \sqcup C_m$ is disconnected.
3. **Hanf-Local Duplicator Strategy (`cycle_ef_duplicator_wins`)**: Whenever $m$ exceeds $(k + r)(2 \cdot 2^r + 1)$ and $2 \cdot 2^r$, any pebble configuration satisfying radius-$2^r$ signed-offset agreement (`LocalAgree`) extends to an $r$-round Duplicator winning strategy between $C_{2m}$ and $C_m \sqcup C_m$.
4. **Graph Connectivity ∉ FO (`conn_not_fo_definable`)**: For every first-order sentence $arphi$, there exists $m \ge 3$ such that $C_{2m}$ is connected, $C_m \sqcup C_m$ is disconnected, and yet $arphi$ has the exact same truth value on both graphs.

## 2. Proof Architecture

- **Back-and-Forth Induction**: Structural induction on `FOForm` proves `ef_game_preserves_fo` directly from `DupWin`.
- **Signed Cyclic Offsets & Pigeonhole Isolation**: In round $r + 1$, if Spoiler plays within signed offset $\pm 2^r$ of an existing pebble, Duplicator mirrors the exact signed offset (`shiftDisj` / `shiftFin`); otherwise, `exists_far_fin` uses finite ball counting (`k * (2 * 2^r + 1) < m`) to place Duplicator's pebble outside all radius-$2^r$ neighborhoods, preserving `LocalAgree` at radius $2^r$.
