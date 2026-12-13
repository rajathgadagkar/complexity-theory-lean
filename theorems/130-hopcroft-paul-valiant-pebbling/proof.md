# Hopcroft–Paul–Valiant Pebbling Core ($\mathbf{DTIME}(t) \subseteq \mathbf{DSPACE}(t / \log t)$, 1977)

## Historical Context

John Hopcroft, Wolfgang Paul, and Leslie Valiant (JACM 1977) proved that every deterministic multitape Turing machine running in time $t(n)$ can be simulated in space $O(t(n) / \log t(n))$, yielding the first super-constant separation between time and space ($\mathbf{DTIME}(t) \subseteq \mathbf{DSPACE}(t / \log t)$) by modeling the block-dependency graph of a computation as a bounded-indegree DAG and bounding its black-pebbling number.

## Proof Walkthrough

1. **Computation DAG & Light-Segment Averaging (`hpv_light_segment_exists`, `hpv_external_edge_averaging`)**:
   - Model a block-level computation as a topologically ordered DAG `CompDAG N` of in-degree $\le d$.
   - Prove the discrete averaging principle `sumNat_exists_le_avg`: any non-empty sum over $k$ terms has at least one term $\le \text{sum} / k$.
   - Partitioning the DAG into $k$ segments of size $B$ guarantees a light segment with $\le d B$ incoming edges (and more generally $\le E / k$ external edges when total external edges are $\le E$).

2. **Black-Pebbling Moves & HPV Space–Time Tradeoff (`trivial_pebble_bound`, `hpv_space_time_tradeoff`)**:
   - Formalize valid black-pebbling plays (`PebbleMove`, `PebblePlay`) with simultaneous pebble count $\le P$ and verify baseline pebbling of any topologically ordered DAG.
   - Combine $N = \lceil T / \Delta \rceil$ blocks of size $\Delta$ with a $P$-pebble strategy ($P \cdot L \le c N$) to prove $(P \cdot \Delta) \cdot L \le c(T + \Delta)$, capturing the $O(t / \log t)$ space bound.

## Lean 4 Formalization Mapping

- `CompDAG`, `segInDeg`, `Pebbled`, `PebbleMove`, `PebblePlay`.
- `hpv_light_segment_exists`, `hpv_external_edge_averaging`, `trivial_pebble_bound`, `hpv_space_time_tradeoff`.
