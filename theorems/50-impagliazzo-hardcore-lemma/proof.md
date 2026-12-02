# Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification

## Historical Context

In 1995, **Russell Impagliazzo** proved the **Hardcore Lemma** in *"Hard-Core Distributions for Somewhat Hard Problems"* (FOCS 1995, pp. 538–545). The lemma reveals a striking structural dichotomy in average-case complexity: if a Boolean function $f$ is even *mildly* hard on average — meaning no small circuit computes $f$ on more than a $1 - \delta$ fraction of inputs — then there exists a $\delta$-dense **hardcore subset** $H$ (or $\delta$-dense measure) on which $f$ is *extremely* hard, with no slightly smaller circuit achieving advantage $> \varepsilon$ over random guessing.

Impagliazzo's Hardcore Lemma immediately yields one of the cleanest proofs of **Yao's XOR Lemma** (Yao 1982): taking the XOR of $k$ independent evaluations $f(x_1) \oplus \dots \oplus f(x_k)$ drives the bias down exponentially because the probability that *none* of $x_1, \dots, x_k$ lands in the $\delta$-dense hardcore set $H$ is at most $(1 - \delta)^k$. Later proofs connected the Hardcore Lemma directly to **boosting** in machine learning (Klivans–Servedio 2003) and **von Neumann's minimax theorem** / Bregman projections (Holenstein 2005; Barak–Hardt–Kale 2009).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.ImpagliazzoHardcore`), we formalize the exact-integer minimax/combining core of Impagliazzo's Hardcore Lemma and the hardcore-to-XOR miss-probability decay:

1. **Pointwise Majority Error–Correlation Inequality (`maj_err_implies_corr_nonpos`)**:
   For any weighted circuit ensemble $E = [(w_1, C_1), \dots, (w_k, C_k)]$ and any input $x$, whenever the weighted majority circuit $\mathrm{weightedMaj}\,E\,x \neq f(x)$, the ensemble's signed correlation satisfies
   $$\sum_{(w, C) \in E} w \cdot \mathrm{corr}(C(x), f(x)) \le 0.$$

2. **Impagliazzo's Majority-Combining Error Bound (`impagliazzo_majority_error_bound`)**:
   If an ensemble $E$ achieves strictly positive total correlation on every $\delta$-dense subset $H \subseteq X$ (where $\delta = \mathrm{num}/\mathrm{den}$), then $\mathrm{weightedMaj}\,E$ errs on **strictly fewer** than $\delta |X|$ inputs:
   $$\mathrm{den} \cdot \bigl|\{x \in X : \mathrm{weightedMaj}\,E\,x \neq f(x)\}\bigr| < \mathrm{num} \cdot |X|.$$

3. **Impagliazzo's Hardcore Lemma (`impagliazzo_hardcore_lemma`, `impagliazzo_minimax_hardcore_set`)**:
   - **Ensemble Form**: If $\mathrm{weightedMaj}\,E$ errs on at least $\delta |X|$ inputs, then there exists a $\delta$-dense subset $H \subseteq X$ on which $E$ has non-positive weighted correlation ($\le 0$).
   - **Minimax Extraction**: Combining this contrapositive with the zero-sum minimax dichotomy for circuit class $\mathcal{C}$ yields a single $\delta$-dense hardcore subset $H \subseteq X$ on which every $C \in \mathcal{C}$ has correlation $\le \varepsilon$.

4. **Hardcore-to-XOR Exponential Miss Decay (`hardcore_miss_decay`)**:
   If $|X \setminus H| \cdot q \le (q - p) \cdot |X|$ (so $H$ has density $\ge p/q$), then across $k$ independent samples the number of tuples missing $H$ completely decays exponentially as $(1 - p/q)^k$:
   $$|X \setminus H|^k \cdot q^k \le (q - p)^k \cdot |X|^k.$$

## Proof Structure

1. **Signed Vote Identity**: `ensemble_corr_eq_score` factors $\sum_j w_j \cdot \mathrm{corr}(C_j(x), f(x)) = \mathrm{voteScore}(E, x) \cdot \mathrm{signBool}(f(x))$, from which `maj_err_implies_corr_nonpos` follows by case analysis on $f(x)$.
2. **Double-Sum Contradiction**: Let $B = \{x \in X : \mathrm{weightedMaj}\,E\,x \neq f(x)\}$. If $|B| \ge \delta |X|$, then $B$ is $\delta$-dense, so the hypothesis gives $\sum_j w_j \sum_{x \in B} \mathrm{corr}(C_j(x), f(x)) > 0$; swapping the double sum via `sumInt_swap` and applying `maj_err_implies_corr_nonpos` yields $\le 0$, contradiction.
3. **Hardcore Extraction & XOR Decay**: Contrapositive yields `impagliazzo_hardcore_lemma` and `impagliazzo_minimax_hardcore_set`; `Nat.mul_pow` and `Nat.pow_le_pow_left` prove `hardcore_miss_decay` using only `[propext]`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/50-impagliazzo-hardcore-lemma/Theorem.lean` (exit code 0, zero warnings).
