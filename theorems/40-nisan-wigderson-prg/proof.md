# The Nisan–Wigderson PRG & Hardness vs. Randomness

## Historical Context

In 1982, **Andrew Chi-Chih Yao** established the **Next-Bit Predictor Equivalence**: a pseudorandom generator fools all polynomial-size distinguishers if and only if no small circuit can predict the next output bit from its prefix with non-negligible advantage over $1/2$. Building on Blum–Micali (1984) and Yao (1982), **Noam Nisan and Avi Wigderson** (1994) revolutionized derandomization by showing that **computational hardness can be traded directly for randomness**: given a Boolean function $f : \{0, 1\}^\ell \to \{0, 1\}$ that is hard to approximate by small circuits, evaluating $f$ on the subsets of a **combinatorial design** $(S_0, \dots, S_{m-1})$ with small pairwise overlaps $|S_i \cap S_j| \le a$ produces a pseudorandom generator stretching $d \ll m$ seed bits to $m$ bits that fools all small circuits—yielding $\mathbf{P} = \mathbf{BPP}$ under natural circuit lower-bound assumptions.

## Mathematical Statements

1. **Yao's Pointwise Predictor Identity (`yaoPred_pointwise`)**:
   For any distinguisher $D : \mathrm{Bool} \to \mathrm{Bool}$, sign bit `flip`, and secret bit $b$, the randomized next-bit predictor $\mathrm{yaoPred}(D, \mathrm{flip}, r) = \text{if } D(r) = \mathrm{flip} \text{ then } r \text{ else } \neg r$ satisfies
   $$\mathrm{predHits}(b) + \mathbf{1}[D(\neg b) = \mathrm{flip}] = 1 + \mathbf{1}[D(b) = \mathrm{flip}].$$
2. **Yao's Distinguisher-to-Predictor Hybrid Reduction (`yao_distinguisher_to_predictor`)**:
   For any sequence of $m + 1$ hybrid distinguisher counts $H(0), \dots, H(m)$ ($m \ge 1$), there exists a coordinate $i < m$ with $|H(0) - H(m)| \le m \cdot |H(i) - H(i + 1)|$.
3. **NW Combinatorial Design Overlap Projection (`nw_overlap_dependence`)**:
   For any $(d, \ell, a)$-design `D : NWDesign m d ℓ a` and any $i \neq j$, fixing all $d - \ell$ seed bits outside $S_i$ to a constant $z$ leaves bit $j$ of `nwPRG f D` depending on **at most $a$ bits** of the active input $x$ on $S_i$ (hence computable by a lookup table of size $\le 2^a$).
4. **NW Seed-Fixing Averaging (`nw_averaging_hard_function`)**:
   If a predictor succeeds on at least $B$ pairs $(z, x) \in Z_s \times X_s$, then there exists a fixed outside-$S_i$ assignment $z^* \in Z_s$ on which the restricted predictor computes $f(x)$ on at least $B / |Z_s|$ active inputs $x \in X_s$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- `yaoPred_pointwise` and `yao_distinguisher_to_predictor` are completely constructive (`[propext, Quot.sound]`).
