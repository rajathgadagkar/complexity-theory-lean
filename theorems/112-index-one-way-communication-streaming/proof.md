# One-Way Communication Lower Bound for $\mathrm{INDEX}_n$ & Streaming Space Bound

## Historical Context

The **Indexing** function $\mathrm{INDEX}_n(x, i) = x_i$ is the canonical workhorse for one-way communication and streaming lower bounds: Alice sends a single message from $x \in \{0,1\}^n$ so Bob can recover any queried bit $x_i$, forcing $\Omega(n)$ bits of communication and $\Omega(n)$ bits of streaming memory for exact set membership.

## Proof Walkthrough

1. **Injectivity (`index_one_way_injective`)**:
   - If `P.alice x = P.alice y`, then for every coordinate $i \in \mathrm{Fin}\ n$, $x_i = \mathrm{bob}(\mathrm{alice}(x), i) = \mathrm{bob}(\mathrm{alice}(y), i) = y_i$, so $x = y$.

2. **Exact Message-Space Lower Bound (`index_one_way_lower_bound`)**:
   - Mapping the $2^n$ distinct vectors `allVecs n` through the injective function `P.alice` into `List.finRange M` forces $2^n \le M$ (at least $n$ bits).

3. **Streaming Set-Membership Space Lower Bound (`streaming_set_membership_space_bound`)**:
   - Any single-pass deterministic streaming algorithm over $\mathrm{Fin}\ n$ with state space $\mathrm{Fin}\ S$ solves $\mathrm{INDEX}_n$ by streaming $\{i : x_i = \mathrm{true}\}$ and sending the resulting memory state, forcing $2^n \le S$.

## Lean 4 Formalization Mapping

- `OneWayIndexProtocol`, `index_one_way_injective`, `index_one_way_lower_bound`.
- `StreamingMembershipAlg`, `streaming_set_membership_space_bound`.
