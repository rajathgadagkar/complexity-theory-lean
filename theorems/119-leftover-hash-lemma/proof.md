# The Leftover Hash Lemma (Impagliazzo–Levin–Luby 1989)

## Historical Context

Russell Impagliazzo, Leonid Levin, and Michael Luby (1989) proved that any **2-universal hash family** $H : X \to [M]$ is a strong randomness extractor: whenever a source $X$ has low collision probability $\mathrm{CP}(X) = \sum_x P(x)^2$, the joint distribution $(H, H(X))$ is close to uniform $(H, U_M)$ in $L_2$ and $L_1$ statistical distance.

## Proof Walkthrough

1. **Bucket-Weight Identities (`sum_bucketWeight`, `sum_bucketWeight_sq`)**:
   - Defining $B(h, y) = \sum_{x : h(x) = y} w(x)$, summing over $y \in [M]$ recovers total weight $W = \sum_x w(x)$, and $\sum_y B(h, y)^2 = \sum_{x_1, x_2} w(x_1) w(x_2) \mathbf{1}[h(x_1) = h(x_2)]$.

2. **Collision Probability Bound (`lhl_collision_bound`)**:
   - Using 2-universality $M \cdot |\{h \in H : h(x_1) = h(x_2)\}| \le |H|$ for all $x_1 \neq x_2$ yields
     $$M \sum_{h \in H} \sum_{y \in [M]} B(h, y)^2 \le |H| \cdot (M \cdot \mathrm{CP} + W^2).$$

3. **$L_2$ Uniformity Bound (`lhl_l2_uniformity_bound`)**:
   - Expanding $\sum_{h, y} (M \cdot B(h, y) - W)^2 = M^2 \sum_{h, y} B(h, y)^2 - |H| M W^2$ and applying `lhl_collision_bound` cancels $|H| M W^2$ identically, yielding
     $$\sum_{h \in H} \sum_{y \in [M]} (M \cdot B(h, y) - W)^2 \le |H| \cdot M^2 \cdot \mathrm{CP}.$$

## Lean 4 Formalization Mapping

- `Universal2`, `bucketWeight`, `sum_bucketWeight`, `sum_bucketWeight_sq`.
- `lhl_collision_bound`, `lhl_l2_uniformity_bound`.
