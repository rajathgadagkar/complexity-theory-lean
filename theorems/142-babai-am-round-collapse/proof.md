# Proof of Theorem 142: Babai's Arthur–Merlin Round-Collapse Theorem ($\mathrm{AM}[k] = \mathrm{AM}[2]$)

## 1. Theorem Statement

Consider any $\mathrm{MA}$ protocol $P$ with $M$ possible Merlin witnesses ($\mathrm{Fin}\, M$) and $R$ Arthur public-coin strings ($\mathrm{Fin}\, R$), defined by a deterministic verifier $V : \mathrm{Fin}\, M \times \mathrm{Fin}\, R \to \mathrm{Bool}$. In the $t$-fold swapped $\mathrm{AM}$ protocol, Arthur first broadcasts $t$ independent public-coin challenges $r = (r_1, \dots, r_t) \in (\mathrm{Fin}\, R)^t$, and Merlin wins ($\mathrm{amWins}(P, r) = \mathrm{true}$) iff there exists a witness $w \in \mathrm{Fin}\, M$ passing all $t$ challenges simultaneously ($\forall j,\, V(w, r_j) = \mathrm{true}$).

1. **Completeness (`ma_to_am_completeness`)**: If there exists $w \in \mathrm{Fin}\, M$ with $V(w, r) = \mathrm{true}$ for all $r \in \mathrm{Fin}\, R$, then $\mathrm{amWins}(P, \vec{r}) = \mathrm{true}$ for all $\vec{r} \in (\mathrm{Fin}\, R)^t$.
2. **Product Amplification (`countTrue_passesAll`)**: For every fixed witness $w \in \mathrm{Fin}\, M$, the exact number of $t$-tuples in $(\mathrm{Fin}\, R)^t$ accepted for $w$ is $(\mathrm{acceptCount}(P, w))^t$.
3. **Soundness (`babai_ma_to_am_soundness`)**: If every witness $w \in \mathrm{Fin}\, M$ is accepted on at most $p$ out of $R$ coins, then the number of $t$-tuples $\vec{r} \in (\mathrm{Fin}\, R)^t$ on which *any* witness $w$ succeeds is at most $M \cdot p^t$ (out of $R^t$ total coin tuples).

## 2. Proof Architecture

- **Enumeration & Product Structure**: We explicitly construct `allCoinTuples t R` of length $R^t$ (`allCoinTuples_length`) via `flatMap` and `Fin.cases`. By induction on $t$, `countTrue_passesAll` decomposes the indicator `passesAll P w (Fin.cases r rs)` into `P.verify w r && passesAll P w rs`, proving that the count over `allCoinTuples (k + 1) R` factors as $\mathrm{acceptCount}(P, w) \cdot (\mathrm{acceptCount}(P, w))^k$.
- **Union Bound (`countTrue_any_le`)**: Using the elementary Boolean bound $\mathrm{countTrue}(p \lor q) \le \mathrm{countTrue}(p) + \mathrm{countTrue}(q)$, induction over `List.finRange M` yields
  $$
  \mathrm{countTrue}(\mathrm{amWins}\, P) \le \sum_{w \in \mathrm{Fin}\, M} \mathrm{countTrue}(\mathrm{passesAll}\, P\, w) = \sum_{w \in \mathrm{Fin}\, M} (\mathrm{acceptCount}\, P\, w)^t \le M \cdot p^t.
  $$
- **Round Collapse ($\mathrm{MA} \subseteq \mathrm{AM} \implies \mathrm{AM}[k] = \mathrm{AM}[2]$)**: Choosing $t = O(\log M)$ shrinks the swapped soundness error $M (p/R)^t$ below any desired constant, turning $\mathrm{MAM}$ into $\mathrm{AAM} = \mathrm{AM}$ and inductively collapsing every constant-round Arthur–Merlin protocol to 2 rounds.
