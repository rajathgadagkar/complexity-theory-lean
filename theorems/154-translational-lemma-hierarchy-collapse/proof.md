# Proof of Theorem 154: Translational Lemma & Hierarchy Collapse

## 1. Theorem Statements

Let `padWord x k := x ++ [false] ++ List.replicate k true` and `PaddedLang L p := { padWord x (p |x|) | x ∈ L }`.

1. **Exact Constructive Decoding (`unpadWord_padWord`)**: `unpadWord (padWord x k) = some x` for all $x \in \{0, 1\}^*$ and $k \in \mathbb{N}$.
2. **Translational Lemma (`translational_lemma`)**: If $\mathrm{NTIME}(f) \subseteq \mathrm{DTIME}(f')$ and $T(n) \le f(n + 1 + p(n))$ for all $n$, then $\mathrm{NTIME}(T) \subseteq \mathrm{DTIME}(n \mapsto f'(n + 1 + p(n)))$.
3. **Upward Collapse Corollaries**:
   - `p_eq_np_implies_e_eq_ne`: $\mathrm{P} = \mathrm{NP} \implies \mathrm{E} = \mathrm{NE}$.
   - `p_eq_np_implies_exp_eq_nexp`: $\mathrm{P} = \mathrm{NP} \implies \mathrm{EXP} = \mathrm{NEXP}$.

## 2. Proof Architecture

- **Prefix-Free Padding**: Appending a `false` separator followed by $k$ `true` bits guarantees that stripping trailing `true`s and the single `false` uniquely recovers $x$, yielding `padWord_injective_payload` and `mem_paddedLang_iff`.
- **Upward Collapse**: Given $L \in \mathrm{NE}$ (time $2^{k(n+2)}$) or $L \in \mathrm{NEXP}$ (time $2^{(n+2)^d}$), padding $L$ by its own time bound places `PaddedLang L p` in $\mathrm{NP} = \mathrm{P}$ (linear time in the padded input length). Applying the polynomial-time deterministic decider $(m+2)^c$ to the padded string of length $n + 1 + p(n)$ yields a deterministic decider in $\mathrm{E}$ (time $2^{c(k+2)(n+2)}$) or $\mathrm{EXP}$ (time $2^{(n+2)^{d+c+3}}$).
