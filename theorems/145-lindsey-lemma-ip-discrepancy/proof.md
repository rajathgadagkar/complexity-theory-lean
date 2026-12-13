# Proof of Theorem 145: Lindsey's Lemma & Inner Product Mod 2 Discrepancy Lower Bound

## 1. Theorem Statements

Let $H_n(x, y) = (-1)^{\langle x, y \rangle} \in \{-1, +1\}$ be the $2^n \times 2^n$ Sylvester–Hadamard matrix for Inner Product Mod 2 ($\mathrm{IP}_2$) on $\{0, 1\}^n$.

1. **Hadamard Orthogonality (`hadamard_orthogonality`)**:
   $$
   \sum_{z \in \{0, 1\}^n} H_n(x, z) H_n(y, z) = \begin{cases} 2^n & \text{if } x = y, \\ 0 & \text{if } x \ne y. \end{cases}
   $$
2. **Lindsey's Lemma (`lindsey_lemma_hadamard`)**: For every pair of subsets $A, B \subseteq \{0, 1\}^n$,
   $$
   \left(\sum_{x \in A, \, y \in B} (-1)^{\langle x, y \rangle}\right)^2 \le 2^n \cdot |A| \cdot |B|.
   $$
3. **Monochromatic Rectangle Bound (`ip2_monochromatic_rect_bound`)**: If $A \times B$ is monochromatic for $\mathrm{IP}_2$ (all entries equal $c \in \{-1, +1\}$), then $|A| \cdot |B| \le 2^n$.
4. **Communication Complexity Lower Bound (`ip2_comm_complexity_lower_bound`)**: Any cover of $\{0, 1\}^n \times \{0, 1\}^n$ by $k$ monochromatic rectangles for $\mathrm{IP}_2$ requires $2^n \le k$, establishing $D(\mathrm{IP}_2) \ge n$.

## 2. Proof Architecture

- **Boolean-Cube Cauchy–Schwarz (`cubeSum_cauchy_schwarz`)**: Proved directly over $\mathbb{Z}$ on $\{0, 1\}^n$ using the non-negativity of $\sum_x (A g(x) - C f(x))^2 = A(AB - C^2)$ where $A = \sum f^2$, $B = \sum g^2$, $C = \sum fg$.
- **Spectral Energy of $H_n \mathbf{1}_B$**: Defining $g(x) = \sum_{y \in B} H_n(x, y)$, we expand $\sum_x g(x)^2 = \sum_{y, z \in B} \sum_x H_n(y, x) H_n(z, x) = 2^n |B|$ via `hadamard_orthogonality` and symmetry of $H_n$. Applying Cauchy–Schwarz to $\mathrm{rectDisc}(A, B) = \sum_x \mathbf{1}_A(x) g(x)$ gives $\mathrm{rectDisc}(A, B)^2 \le |A| \cdot 2^n |B|$.
- **Rectangle Bound & $D(\mathrm{IP}_2) \ge n$**: On a monochromatic rectangle, $\mathrm{rectDisc}(A, B) = c |A| |B|$ with $c^2 = 1$, so $(|A||B|)^2 \le 2^n |A||B|$, hence $|A||B| \le 2^n$. Summing over $k$ covering rectangles gives $2^{2n} \le k \cdot 2^n$, so $2^n \le k$.
