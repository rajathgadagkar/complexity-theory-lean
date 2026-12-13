# Proof of Theorem 144: Lovász Local Lemma & Moser–Tardos Entropy Compression

## 1. Theorem Statements

### Part 1: Symmetric Lovász Local Lemma (`symmetric_lll_existence`, Erdős–Lovász 1975)
Let $\mathrm{Fin}\, \Omega$ ($\Omega > 0$) be a finite uniform probability space, $A_1, \dots, A_m : \mathrm{Fin}\, \Omega \to \mathrm{Bool}$ be $m$ bad events, and $\mathrm{dep} : \mathrm{Fin}\, m \times \mathrm{Fin}\, m \to \mathrm{Bool}$ be a dependency graph predicate with maximum degree $d \ge 1$ such that:
- Every event $i$ has at most $d$ neighbors: $|\{j : \mathrm{dep}(i, j) = \mathrm{true}\}| \le d$.
- Every event $i$ is mutually independent of all subsets $T$ of non-neighbors:
  $$
  \mathrm{eventCount}(A_i \land \mathrm{avoidAll}(A, T)) \cdot \Omega = \mathrm{eventCount}(A_i) \cdot \mathrm{eventCount}(\mathrm{avoidAll}(A, T)).
  $$
- The sharp symmetric LLL condition holds for every $i \in \mathrm{Fin}\, m$:
  $$
  (d + 1)^{d + 1} \cdot \mathrm{eventCount}(A_i) \le d^d \cdot \Omega
  \qquad\Bigl(\text{i.e., } \Pr[A_i] \le \frac{d^d}{(d + 1)^{d + 1}}\Bigr).
  $$
Then there exists an outcome $\omega \in \mathrm{Fin}\, \Omega$ avoiding all $m$ bad events simultaneously ($\forall i,\, A_i(\omega) = \mathrm{false}$).

### Part 2: Moser–Tardos Entropy Compression (`moser_tardos_entropy_compression`, 2009 / 2010)
If every non-terminating $T$-step resampling run on a random tape $r \in \mathrm{Fin}\, R$ injects into a compressed transcript space $\mathrm{Fin}\, C$ with $C < R$, then there exists a random tape $r \in \mathrm{Fin}\, R$ on which the resampling algorithm terminates in fewer than $T$ steps.

## 2. Proof Architecture

- **Strong Induction on $|S|$ (`symmetric_lll_existence`)**: We prove simultaneously for all duplicate-free subsets $S \subseteq \mathrm{Fin}\, m$ of size $\le k$:
  1. $0 < \mathrm{eventCount}(\mathrm{avoidAll}(A, S))$, and
  2. For every $i \notin S$, $(d + 1) \cdot \mathrm{eventCount}(A_i \land \mathrm{avoidAll}(A, S)) \le \mathrm{eventCount}(\mathrm{avoidAll}(A, S))$ (equivalently $\Pr[A_i \mid \bigcap_{j \in S} \neg A_j] \le \frac{1}{d + 1}$).
  Partitioning $S$ into $S_1 = \{j \in S : \mathrm{dep}(i, j)\}$ (size $r \le d$) and $S_2 = \{j \in S : \neg \mathrm{dep}(i, j)\}$:
  - Numerator: $\mathrm{eventCount}(A_i \land \mathrm{avoidAll}(A, S)) \le \mathrm{eventCount}(A_i \land \mathrm{avoidAll}(A, S_2))$.
  - Denominator chain (`hchain`): Iterating the induction hypothesis across the $r \le d$ elements of $S_1$ yields $d^r \cdot \mathrm{eventCount}(\mathrm{avoidAll}(A, S_2)) \le (d + 1)^r \cdot \mathrm{eventCount}(\mathrm{avoidAll}(A, S))$, which scales to $d^d \cdot \mathrm{eventCount}(\mathrm{avoidAll}(A, S_2)) \le (d + 1)^d \cdot \mathrm{eventCount}(\mathrm{avoidAll}(A, S))$.
  - Combining with mutual independence from $S_2$ and the sharp condition $(d + 1)^{d + 1} |A_i| \le d^d \Omega$ cancels $(d + 1)^d \Omega > 0$ to close the induction.
- **Entropy Compression (`moser_tardos_entropy_compression`)**: If no tape terminated, `encode` would give an injection $\mathrm{Fin}\, R \hookrightarrow \mathrm{Fin}\, C$; mapping `List.finRange R` preserves `Nodup` and yields $R \le C$, contradicting $C < R$.
