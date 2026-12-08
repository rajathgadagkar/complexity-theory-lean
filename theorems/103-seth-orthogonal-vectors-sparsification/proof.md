# Fine-Grained Complexity: $\mathrm{SETH} \implies \mathrm{OVH}$ & Sparsification Core

## Historical Context

Impagliazzo, Paturi, and Zane (2001) formulated the **Exponential Time Hypothesis (ETH)** and **Strong Exponential Time Hypothesis (SETH)** along with the **Sparsification Lemma**. Ryan Williams (2005) proved that any truly subquadratic $O(N^{2-\varepsilon}\mathrm{poly}(d))$ algorithm for **Orthogonal Vectors (OV)** solves CNF-SAT in $O(2^{(1-\varepsilon/2)n}\mathrm{poly}(m))$ time, refuting SETH.

## Proof Walkthrough

1. **Split-and-List Reduction (`cnfSat_iff_orthogonal_vectors`)**:
   - Partition the $n = n_L + n_R$ variables into left and right halves. For each left assignment $\alpha_L \in \{0,1\}^{n_L}$ and right assignment $\alpha_R \in \{0,1\}^{n_R}$, define clause-unsatisfaction indicator vectors `vecL φ αL` and `vecR φ αR` in $\{0,1\}^m$.
   - A pair $(\alpha_L, \alpha_R)$ forms a satisfying assignment `combineAssign αL αR` if and only if no clause is simultaneously unsatisfied by both halves, i.e., `Orthogonal (vecL φ αL) (vecR φ αR)`.

2. **Exact Enumeration & Quantitative Tradeoff (`allAssigns_length`, `balanced_ov_square_eq_two_pow`)**:
   - `allAssigns k` enumerates all $2^k$ assignments; on a balanced split $n_L = n_R = k$, $N^2 = (2^k)^2 = 2^{2k} = 2^n$, establishing the exact quadratic-to-exponential correspondence.

3. **Sparsification Sunflower Splitting (`sunflower_clause_split`)**:
   - A sunflower of clauses $\{C \lor P_1, \dots, C \lor P_r\}$ with core $C$ is satisfied by $\alpha$ iff either $\alpha$ satisfies $C$ or $\alpha$ satisfies every petal $P_i$ individually.

## Lean 4 Formalization Mapping

- `Lit`, `Clause`, `CNF`, `combineAssign`, `vecL`, `vecR`, `Orthogonal`.
- `cnfSat_iff_orthogonal_vectors`, `allAssigns_length`, `balanced_ov_square_eq_two_pow`, `sunflower_clause_split`.
