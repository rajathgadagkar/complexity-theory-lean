# Yao's XOR Lemma (Hardness Amplification from Hardcore Sets)

## Historical Context

In 1982, **Andrew Chi-Chih Yao** (*"Theory and Applications of Trapdoor Functions"*, FOCS 1982, pp. 80–91) stated the **XOR Lemma**: if a Boolean function $f$ is mildly hard on average (no small circuit computes $f$ with success $> 1 - \delta$), then the $k$-fold XOR $f^{\oplus k}(x_1, \dots, x_k) = f(x_1) \oplus \dots \oplus f(x_k)$ is *exponentially* hard on average, with bias decaying as $(1 - \delta)^k + \varepsilon$. Full published proofs were later given by Levin (1987), **Oded Goldreich, Noam Nisan, and Avi Wigderson** (1995/2011), and **Russell Impagliazzo** (1995), whose Hardcore Lemma (Theorem 50) yields the cleanest conceptual proof of Yao's XOR Lemma.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.YaosXORLemma`), we formalize the exact-integer Hardcore-to-XOR amplification theorem:

1. **Exact $k$-Tuple Partition (`sumInt_partition`, `xor_advantage_split`)**:
   Partitioning $X^k$ into **miss tuples** (no coordinate in hardcore set $H$) and **hit tuples** (at least one coordinate in $H$), any function $g : X^k \to \{-1, +1\}$ satisfies:
   $$\left|\sum_{T \in X^k} g(T)\right| \le |\mathrm{Miss}| + \left|\sum_{T \in \mathrm{Hit}} g(T)\right|.$$

2. **Yao's XOR Lemma (`yaos_xor_lemma`)**:
   Suppose $f : X \to \mathrm{Bool}$ has a $\delta$-dense hardcore set $H \subseteq \mathrm{dom}$ ($\delta = p/q$, so $|\mathrm{Miss}| \cdot q^k \le (q - p)^k \cdot |\mathrm{dom}|^k$) such that on hit tuples $\mathrm{Hit}$, any small circuit $C$ has conditional advantage at most $\varepsilon = \mathrm{epsNum} / \mathrm{epsDen}$. Then the overall advantage of $C$ at predicting $f^{\oplus k}$ over $\mathrm{dom}^k$ satisfies:
   $$(\mathrm{epsDen} \cdot q^k) \cdot \left|\sum_{T \in \mathrm{dom}^k} \mathrm{corr}\bigl(C(T), f^{\oplus k}(T)\bigr)\right| \le \bigl((q - p)^k \cdot \mathrm{epsDen} + \mathrm{epsNum} \cdot q^k\bigr) \cdot |\mathrm{dom}|^k,$$
   i.e., $\mathrm{adv}(C, f^{\oplus k}) \le (1 - \delta)^k + \varepsilon$!

## Proof Structure

1. **Partition & Triangle Inequality**: `sumInt_partition` splits the correlation sum into `filter hitsH` and `filter (!hitsH ·)`; bounding each miss-tuple correlation by $1$ yields `xor_advantage_split`.
2. **Quantitative Combination**: Multiplying `xor_advantage_split` by `epsDen * q^k`, applying `hmiss` to the miss term and `hhit` plus `hit.length ≤ |dom|^k` to the hit term proves `yaos_xor_lemma`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/64-yaos-xor-lemma/Theorem.lean` (exit code 0, zero warnings).
