# Proof of Theorem 163: Hamming Sphere-Packing & Gilbert–Varshamov Coding Bounds

## 1. Theorem Statements

Let `hammingVol n r` denote the volume $V(n, r) = \sum_{j=0}^{r} inom{n}{j}$ of a Hamming ball of radius $r$ in $\{0, 1\}^n$.

1. **Hamming Sphere-Packing Upper Bound (`hamming_sphere_packing_bound`)**: For any binary code $C : \mathrm{Fin}\,M 	o \{0, 1\}^n$ with minimum pairwise Hamming distance $\ge 2t + 1$,
   $$
   M \cdot V(n, t) \le 2^n.
   $$
2. **Gilbert–Varshamov Lower Bound (`gilbert_varshamov_bound`)**: For any $n, d \in \mathbb{N}$ and $M \ge 1$ with $(M - 1) \cdot V(n, d - 1) < 2^n$ (when $d \ge 1$), there exists a binary code $C : \mathrm{Fin}\,M 	o \{0, 1\}^n$ of minimum pairwise Hamming distance $\ge d$.

## 2. Proof Architecture

- **Exact Hamming Ball Volume**: We prove `ballCount_eq_hammingVol`, showing that for every center $c \in \{0, 1\}^n$, the number of words within Hamming distance $r$ of $c$ equals $\sum_{j=0}^{r} inom{n}{j}$ independently of $c$.
- **Disjoint Balls (Hamming)**: By the triangle inequality `hammingDist_triangle`, balls of radius $t$ around distinct codewords are pairwise disjoint, so summing their sizes cannot exceed $2^n$.
- **Greedy Packing (Gilbert–Varshamov)**: By induction on $M$, the union of $M - 1$ balls of radius $d - 1$ covers at most $(M - 1) \cdot V(n, d - 1) < 2^n$ points of $\{0, 1\}^n$, guaranteeing a fresh codeword at distance $\ge d$ from all previously chosen codewords.
