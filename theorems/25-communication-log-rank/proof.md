# Proof Walkthrough & History — Theorem 25: Deterministic Communication Complexity — The Log-Rank Lower Bound

## Historical Context

In 1982, Kurt Mehlhorn and Erik M. Schmidt introduced the linear-algebraic **rank method** for two-party deterministic communication complexity: for every Boolean function $f : X \times Y \to \{0, 1\}$ and every field $F$,
$$D(f) \;\ge\; \lceil \log_2 \mathrm{rank}_F(M_f) \rceil,$$
where $M_f$ is the $0/1$ communication matrix of $f$. Lovász and Saks (1988) later posed the celebrated **Log-Rank Conjecture**, asking whether $D(f) \le \mathrm{poly}(\log \mathrm{rank}_{\mathbb{R}}(M_f))$, which remains one of the deepest open problems in communication complexity.

## Proof Architecture

1. **Matrix Factorization Rank over an Arbitrary Field `F` (`HasRankLe`):**
   - A matrix $M : X \to Y \to F$ has rank $\le r$ iff $M(x, y) = \sum_{k < r} U(x, k) \cdot V(y, k)$ for some $U : X \to \mathrm{Fin}\,r \to F$ and $V : Y \to \mathrm{Fin}\,r \to F$.
2. **Mehlhorn–Schmidt Protocol Decomposition (`protocol_hasRankLe_oneLeaves`, `log_rank_lower_bound`):**
   - By structural induction on `Protocol X Y` (with **zero `Classical.choice`**), `commMat P.eval` admits a rank-`P.oneLeaves` factorization:
     - `leaf false` has rank $0$; `leaf true` has rank $1$ ($U = \mathbf{1}, V = \mathbf{1}$).
     - `alice send p0 p1` concatenates the rank-$r_0$ and rank-$r_1$ factorizations of `p0` and `p1`, gating Alice's rows by `send x`.
     - `bob send p0 p1` is symmetric, gating Bob's columns by `send y`.
   - Since `P.oneLeaves ≤ P.leaves ≤ 2 ^ P.depth`, any lower bound `∀ r < R, ¬ HasRankLe (commMat f) r` forces $R \le 2^{\mathrm{depth}(P)}$.
3. **Full Rank of the Identity Matrix (`identity_not_rank_lt`, `eq_log_rank_lower_bound`):**
   - Proves over **any field $F$** via Gaussian-elimination / Schur-complement induction on $N$ that the $N \times N$ identity matrix `idMat N` has no rank-$r$ factorization for $r < N$: pick a pivot $k_0$ with $U(0, k_0) \neq 0$ and eliminate column $k_0$ and row $0$ to produce a rank-$(r-1)$ factorization of `idMat (N - 1)`.
   - Instantiating with the concrete binary field `Field Bool` ($\mathbb{F}_2$) yields $D(\mathrm{EQ}_n) \ge n$ (`eq_log_rank_lower_bound`).

## Lean 4 Mapping

| Mathematical Result | Lean 4 Declaration |
|---|---|
| Protocol decomposition $\mathrm{rank}_F(M_P) \le \mathrm{oneLeaves}(P)$ | `protocol_hasRankLe_oneLeaves` |
| Mehlhorn–Schmidt Log-Rank Lower Bound ($R \le 2^{D(f)}$) | `log_rank_lower_bound` |
| Full rank of $I_N$ over any field $F$ | `identity_not_rank_lt` |
| Equality lower bound $D(\mathrm{EQ}_n) \ge n$ via $\mathbb{F}_2$-rank | `eq_log_rank_lower_bound` |
