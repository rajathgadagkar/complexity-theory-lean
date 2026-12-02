# The Alon–Chung Expander Mixing Lemma & Random-Walk RP Amplification

## Historical Context

In 1988, **Noga Alon** and **Fan R. K. Chung** proved the **Expander Mixing Lemma** in *"Explicit Construction of Linear Sized Tolerant Networks"* (Discrete Mathematics 72(1–3), 15–19). The lemma quantifies the pseudorandomness of $d$-regular expander graphs: if the second-largest eigenvalue (in absolute value) of the adjacency matrix $A$ is at most $\lambda$, then the number of edges $e(S, T)$ between *any* two vertex subsets $S, T \subseteq V$ is within $\lambda \sqrt{|S| |T|}$ of its expectation $\frac{d}{n} |S| |T|$ in a random graph of the same density.

Around the same time, **Miklós Ajtai, János Komlós, and Endre Szemerédi** (1987, *"Deterministic Simulation in LOGSPACE"*, STOC 1987, pp. 132–140) introduced **expander random walks** to derandomize and amplify probabilistic algorithms ($\mathbf{RP}$ and $\mathbf{BPP}$) with minimal randomness. Rather than drawing $t$ independent $r$-bit random strings ($t r$ bits) to reduce $\mathbf{RP}$ error from $1/2$ to $2^{-t}$, taking a $t$-step walk on a constant-degree $d$-regular expander requires only $r + O(t \log d)$ random bits while still achieving exponential error decay!

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ExpanderMixing`), we formalize the spectral core of the Alon–Chung Expander Mixing Lemma and random-walk $\mathbf{RP}$ amplification completely in exact integer arithmetic:

1. **Exact Integer Cauchy–Schwarz Inequality (`cauchy_schwarz_int`)**:
   For any finite list $V$ and functions $f, g : \alpha \to \mathbb{Z}$,
   $$\left(\sum_{v \in V} f(v) g(v)\right)^2 \le \left(\sum_{v \in V} f(v)^2\right) \left(\sum_{v \in V} g(v)^2\right).$$

2. **Zero-Mean Orthogonal Decomposition (`zeroMeanVec_sum`, `zeroMeanVec_norm_sq`)**:
   For any subset $S \subseteq V$ ($n = |V|$), the scaled zero-mean indicator $v_S^\perp(x) = n \cdot \mathbf{1}_S(x) - |S|$ satisfies:
   $$\sum_{x \in V} v_S^\perp(x) = 0 \qquad \text{and} \qquad \sum_{x \in V} \bigl(v_S^\perp(x)\bigr)^2 = n \cdot |S| \cdot (n - |S|).$$

3. **Alon–Chung Expander Mixing Lemma (`expander_mixing_lemma`, `expander_mixing_standard`)**:
   For any $d$-regular graph $G = (V, A)$ with $n = |V| > 0$ and spectral bound $\lambda$ on zero-mean vectors ($\|A w\|_2^2 \le \lambda^2 \|w\|_2^2$ whenever $\sum_{v \in V} w(v) = 0$), and every pair of subsets $S, T \subseteq V$:
   $$\bigl(n \cdot e(S, T) - d \cdot |S| \cdot |T|\bigr)^2 \le \lambda^2 \cdot |S|(n - |S|) \cdot |T|(n - |T|),$$
   and the standard corollary:
   $$\bigl(n \cdot e(S, T) - d \cdot |S| \cdot |T|\bigr)^2 \le \lambda^2 \cdot n^2 \cdot |S| \cdot |T|.$$

4. **Random-Walk $\mathbf{RP}$ Amplification (`rp_one_step_bad_edges`, `rp_walk_amplification`)**:
   - **One-step bad-set contraction**: For any bad (non-witness) set $B \subseteq V$ and $\lambda \ge 0$,
     $$n \cdot e(B, B) \le d \cdot |B|^2 + \lambda \cdot |B| (n - |B|).$$
   - **Exponential walk decay**: If each walk step contracts the bad-walk count by factor $p/q$ (`badWalks (k + 1) * q ≤ p * badWalks k`), then after $t$ steps `badWalks t * q^t ≤ p^t * badWalks 0`.

## Proof Structure

1. **Lagrange Identity**: Expanding the nonnegative double sum $\sum_{u, v \in V} (f(u)g(v) - f(v)g(u))^2 \ge 0$ yields $2(\sum f^2)(\sum g^2) - 2(\sum fg)^2 \ge 0$, proving `cauchy_schwarz_int`.
2. **Bilinear Identity (`bilinear_zeroMean_eq`)**: Using row- and column-regularity of $A$, we prove the exact identity $\langle v_S^\perp, A v_T^\perp \rangle = n \bigl(n \cdot e(S, T) - d \cdot |S| \cdot |T|\bigr)$.
3. **Spectral Application**: Applying `cauchy_schwarz_int` to $u = v_S^\perp$ and $A v_T^\perp$, invoking `G.spectral_bound` on $v_T^\perp$, substituting `zeroMeanVec_norm_sq`, and canceling $n^2 > 0$ yields the sharp Alon–Chung bound.
4. **$\mathbf{RP}$ Amplification**: Setting $S = T = B$ and taking integer square roots gives `rp_one_step_bad_edges`; induction on $t$ gives `rp_walk_amplification`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/46-expander-mixing-lemma-rp/Theorem.lean` (exit code 0, zero warnings).
