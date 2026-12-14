# Proof of Theorem 156: Karp's 3-SAT → Subset-Sum → Partition Reductions

## 1. Theorem Statements

1. **Subset-Sum ↔ Partition (`subsetSum_iff_partition`)**: For any multiset `xs : List Nat` and target $t \le \sum xs$, `HasSubsetSum xs t ↔ HasPartition (xs ++ [total + 1 - t, t + 1])`.
2. **3-SAT ↔ Subset-Sum (`sat3_iff_karp_subsetSum`)**: For every 3-CNF formula $arphi$ over $n$ variables and $m$ clauses, there exists a polynomial-time constructible Subset-Sum instance `(items, target)` using base-10 positional columns such that `Sat3 φ ↔ HasSubsetSum items target`.

## 2. Proof Architecture

- **Subset-Sum → Partition**: Appending the two padding elements $A = (\sum xs) + 1 - t$ and $B = t + 1$ makes the total sum $2(\sum xs + 1)$, so any equal-sum partition splits into one half containing $A$ and the other containing $B$ (since $A + B = \sum xs + 2 > \sum xs + 1$), forcing the remaining elements paired with $A$ to sum to exactly $t$.
- **3-SAT → Subset-Sum**: Each variable $i$ receives a column $10^{m+i}$ with true/false weights $(t_i, f_i)$ and each clause $j$ receives a column $10^j$ with target digit $3$ and slack items $1 \cdot 10^j, 1 \cdot 10^j$. Because each column sum is bounded by $5 < 10$, base-10 digit extraction is completely carry-free (`digit_no_carry`), proving exact equivalence between satisfying assignments and subset sums.
