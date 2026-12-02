# Black–White Pebbling Games and Time–Space Tradeoffs

## Historical Context

The **pebble game** on directed acyclic graphs (DAGs), introduced by Paterson and Hewitt (1970) and developed by Cook (1974), Paul, Tarjan, and Celoni (1977), and Gilbert, Lengauer, and Tarjan (1980), models deterministic (**black**) and nondeterministic (**white**) space usage in straight-line computations and proof complexity.

## Proof Walkthrough

1. **Complete Binary Tree Size (`allPos_length`)**:
   - `allPos h` enumerates all positions in the complete binary tree $T_h$ of height $h$, with length $2^{h+1} - 1$.

2. **Black Pebbling Space Lower Bound (`tree_black_pebble_lower_bound`)**:
   - By induction on tree height $h$: in any valid black pebbling trace starting from $0$ pebbles and ending with a pebble on the root `.here`, let $i$ be the first step where `.here` is pebbled. At step $i - 1$, both children `.left .here` and `.right .here` must be pebbled.
   - Let $s_0$ and $t_0$ be the last steps $\le i - 1$ at which the left and right subtrees are completely empty. Whichever subtree becomes nonempty *later* ($\max(s_0, t_0)$) defines a valid sub-trace of height $h - 1$ that reaches its root while the sibling subtree retains at least $1$ pebble throughout, giving $(h - 1 + 1) + 1 = h + 1$ simultaneous pebbles.

3. **Single-Step & Time–Space Bounds (`validBlackMove_count_le_succ`, `pebble_time_ge_space`)**:
   - Every valid black pebbling move increases the pebble count by at most $1$, so reaching $K$ pebbles from an empty configuration requires at least $K$ moves (`trace[i].blackCount ≤ i`).

## Lean 4 Formalization Mapping

- `TreePos`, `PebConfig`, `allPos`, `allPos_length`: Complete binary tree positions and vertex count $2^{h+1} - 1$.
- `ValidBlackMove`, `IsBlackTrace`, `validBlackMove_congr`: Inductive black pebbling transition relation.
- `tree_black_pebble_lower_bound`: $h + 1$ black pebble lower bound on $T_h$.
- `validBlackMove_count_le_succ`, `pebble_time_ge_space`: Single-step pebble bound and time lower bound.
