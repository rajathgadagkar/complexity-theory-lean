# Proof of Theorem 141: Discrete Cheeger's Inequality ($\lambda_2 / 2 \le h(G)$)

## 1. Theorem Statement

Let $G = (V, E)$ be a finite simple $d$-regular undirected graph on $n = |V|$ vertices, and let $\lambda_2 = \lambda_{\mathrm{num}} / \lambda_{\mathrm{den}}$ ($\lambda_{\mathrm{num}} \ge 0$, $\lambda_{\mathrm{den}} > 0$) be a spectral lower bound on the normalized Laplacian Rayleigh quotient: for every non-constant integer vector $f : V \to \mathbb{Z}$ orthogonal to the all-ones vector ($\sum_{v \in V} f(v) = 0$),
$$
\lambda_{\mathrm{num}} \cdot 2d \sum_{v \in V} f(v)^2 \le \lambda_{\mathrm{den}} \sum_{u, v \in V} A_{u,v} (f(u) - f(v))^2.
$$
Then for every vertex cut $S \subseteq V$ with $0 < |S| \le n/2$, letting $e(S, \bar{S})$ be the number of undirected edges crossing the cut ($2 e(S, \bar{S}) = \sum_{u,v} A_{u,v} \mathbf{1}[u \in S \oplus v \in S]$), we have
$$
\lambda_{\mathrm{num}} \cdot d |S| \le 2 \lambda_{\mathrm{den}} \cdot e(S, \bar{S}),
$$
equivalently $\frac{\lambda_2}{2} \le \frac{e(S, \bar{S})}{d |S|} = h(S)$, and hence $\lambda_2 / 2 \le h(G)$.

## 2. Proof Architecture

1. **Centered Indicator Vector (`centeredInd`)**:
   Define $f_S : \mathrm{Fin}\, n \to \mathbb{Z}$ by
   $$
   f_S(v) = \begin{cases} n - |S| & \text{if } v \in S, \\ -|S| & \text{if } v \notin S. \end{cases}
   $$
2. **Orthogonality (`centered_indicator_orthog`)**:
   Rewriting $f_S(v) = n \cdot \mathbf{1}_S(v) - |S|$ gives $\sum_v f_S(v) = n |S| - n |S| = 0$.
3. **Exact $\ell_2$ Norm Squared (`centered_indicator_norm_sq`)**:
   Expanding $f_S(v)^2 = (n^2 - 2n|S|)\mathbf{1}_S(v) + |S|^2$ and summing over $v \in \mathrm{Fin}\, n$ yields
   $$
   \sum_{v \in V} f_S(v)^2 = (n^2 - 2n|S|)|S| + n|S|^2 = n |S| (n - |S|).
   $$
4. **Laplacian Quadratic Form (`centered_indicator_laplacian`)**:
   Whenever $u, v$ lie on the same side of the cut, $f_S(u) - f_S(v) = 0$; whenever they lie on opposite sides, $|f_S(u) - f_S(v)| = n$, so $(f_S(u) - f_S(v))^2 = n^2$. Summing over all ordered adjacent pairs $(u, v)$ yields
   $$
   \sum_{u, v} A_{u,v} (f_S(u) - f_S(v))^2 = n^2 \cdot \mathrm{cutEdgesOrdered}(G, S) = 2 n^2 e(S, \bar{S}).
   $$
5. **Cancellation & Half-Cut Bound (`cheeger_easy_direction`)**:
   Since $2|S| \le n$, we have $n \le 2(n - |S|)$, so
   $$
   (\lambda_{\mathrm{num}} \cdot d |S|) \cdot n^2 \le \lambda_{\mathrm{num}} \cdot 2d \cdot n |S| (n - |S|) \le \lambda_{\mathrm{den}} \cdot 2 n^2 e(S, \bar{S}) = (2 \lambda_{\mathrm{den}} e(S, \bar{S})) \cdot n^2.
   $$
   Since $0 < |S|$ implies $0 < n$ and $0 < n^2$, canceling $n^2$ yields $\lambda_{\mathrm{num}} \cdot d |S| \le 2 \lambda_{\mathrm{den}} e(S, \bar{S})$.
