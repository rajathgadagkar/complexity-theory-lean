# Toda's Theorem: Modulus-Amplifying Polynomials & PH ⊆ P^{#P}

## Historical Context

In 1991, **Seinosuke Toda** proved one of the most astonishing theorems in structural complexity theory (awarded the 1998 Gödel Prize): **the entire Polynomial Hierarchy is contained in $\mathbf{P}^{\sharp\mathbf{P}}$** (and in fact $\mathbf{P}^{\mathbf{PP}}$)—meaning that a deterministic polynomial-time machine making a **single** counting query can decide any $\mathbf{PH}$ language with arbitrarily many alternating quantifiers!

Toda's proof proceeds in two iconic stages:
1. **Stage 1 (Valiant–Vazirani Isolation)**: Using the Valiant–Vazirani isolation lemma (Theorem 18), $\mathbf{PH} \subseteq \mathbf{BP} \cdot \oplus\mathbf{P}$ (randomized parity-counting).
2. **Stage 2 (Modulus-Amplifying Polynomials)**: Using the **nonnegative** polynomial $T(x) = 3x^4 + 4x^3$—crucially nonnegative so $\sharp\mathbf{P}$ remains closed under composition without subtraction—Toda amplifies parity congruences modulo $2$ to exact congruences modulo $M = 2^{2^r} > |R|$. Summing $T^{(r)}(c(a))$ across all random branches $a \in R$ produces a single $\sharp\mathbf{P}$ integer $S$ whose residue modulo $M$ recovers the **exact** number of odd-parity branches!

## Mathematical Statements

Define $T(x) = 3x^4 + 4x^3 : \mathbb{N} \to \mathbb{N}$ (`todaPoly`) and its $r$-fold iterate $T^{(r)}$ (`todaIter`).

1. **Quadratic Modulus Squaring (`todaPoly_mod_zero`, `todaPoly_mod_neg_one`)**:
   - $m \mid x \implies m^2 \mid T(x)$.
   - $m \mid (x + 1) \implies m^2 \mid (T(x) + 1)$, proved via the exact natural-number factorization $3x^4 + 4x^3 + 1 = (x + 1)^2 (3x^2 - 2x + 1)$.
2. **Exponential Parity Amplification (`todaIter_even`, `todaIter_odd`)**:
   - $2 \mid x \implies 2^{2^r} \mid T^{(r)}(x)$.
   - $x \equiv 1 \pmod 2 \implies 2^{2^r} \mid (T^{(r)}(x) + 1)$.
3. **Exact Odd-Branch Recovery (`toda_exact_odd_count_recovery`)**:
   For any finite list of random branches `rs` with witness counts $c : \alpha \to \mathbb{N}$ and $M = 2^{2^r} > |\mathrm{rs}|$, the single $\sharp\mathbf{P}$ sum $S = \sum_{a \in \mathrm{rs}} T^{(r)}(c(a))$ satisfies
   $$\mathrm{oddCount}(\mathrm{rs}, c) = (M - (S \bmod M)) \bmod M.$$
4. **$\mathbf{BP} \cdot \oplus\mathbf{P} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$ & Toda's Theorem (`bp_oplus_in_p_sharpp`, `toda_theorem`)**:
   Every $\mathbf{BP} \cdot \oplus\mathbf{P}$ promise is decided deterministically from the single $\sharp\mathbf{P}$ query $S$, yielding $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses Toda's exact nonnegative polynomial $3x^4 + 4x^3$ over `Nat`; `todaPoly_mod_zero` and `todaIter_even` depend only on `[propext]`, and `toda_theorem` depends on **zero axioms**.
