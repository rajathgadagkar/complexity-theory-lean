# Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$)

## Historical Context

In 1978, **Leonard M. Adleman** (2002 Turing Award) proved in *"Two Theorems on Random Polynomial Time"* (FOCS 1978, pp. 75–83) that randomness can always be replaced by polynomial-size non-uniform advice: $\mathbf{BPP} \subseteq \mathbf{P/poly}$. By amplifying a $\mathbf{BPP}$ algorithm's error probability below $2^{-n}$ via $O(n)$ independent majority repetitions, a union bound over all $2^n$ inputs of length $n$ guarantees the existence of a single fixed random string $r_n^*$ that works simultaneously on *every* $n$-bit input — yielding a polynomial-size deterministic Boolean circuit family.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.AdlemanBPP`), we formalize Adleman's complete proof in exact `Nat` arithmetic with zero floating point or real analysis:

1. **Exact Integer Moment-Generating Identity (`sum_weight_allTuples`)**:
   Over all $t$-tuples $T \in R^t$ drawn from a finite coin space $R$ of size $m$,
   $$\sum_{T \in R^t} 2^{\mathrm{tupleErrs}(M, x, b, T)} = \bigl(m + \mathrm{errCount}(x)\bigr)^t.$$

2. **Pure-`Nat` Chernoff Majority Amplification (`adleman_chernoff_bound`)**:
   Whenever $4 \cdot \mathrm{errCount}(x) \le m$ (error probability $\le 1/4$), taking the majority vote over $2k$ independent trials satisfies
   $$\mathrm{badTuples}(x) \cdot 32^k \le 25^k \cdot m^{2k}.$$

3. **Exact Exponential Arithmetic Bound (`adleman_arith`)**:
   Because $2 \cdot 25^3 = 31250 < 32768 = 32^3$, every $n \in \mathbb{N}$ satisfies
   $$2^n \cdot 25^{3n + 1} < 32^{3n + 1}.$$

4. **Adleman's Theorem (`adlemans_theorem`)**:
   For any finite input list `inputs` of size $\le 2^n$, any nonempty coin space `R_dom`, and any $\mathbf{BPP}$ decider $M$ with error $\le 1/4$ on every $x \in \mathrm{inputs}$, there **exists a single fixed advice tuple** $r^* \in R^{6n + 2}$ such that $\mathrm{majVote}\,M\,x\,r^* = L(x)$ for **every** $x \in \mathrm{inputs}$ with zero error!

## Proof Structure

1. **MGF Identity**: Induction on $t$ factors the sum over $R^{t+1}$ into $(m + \mathrm{errCount}(x)) \cdot \sum_{R^t} 2^{\mathrm{errs}}$.
2. **Chernoff Bound**: Any tuple where majority errs has at least $k$ erroneous coordinates (`majVote_err_implies_half_errs`), so its weight is $\ge 2^k$; multiplying by $4^{2k} = 16^k$ yields $\mathrm{badTuples}(x) \cdot 32^k \le 25^k \cdot m^{2k}$.
3. **Union Bound & Advice Extraction**: Assuming every tuple fails on at least one input forces $m^{6n+2} \cdot 32^{3n+1} \le 2^n \cdot 25^{3n+1} \cdot m^{6n+2}$, canceling $m^{6n+2} > 0$ to contradict `adleman_arith`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/56-adlemans-theorem-bpp-ppoly/Theorem.lean` (exit code 0, zero warnings).
