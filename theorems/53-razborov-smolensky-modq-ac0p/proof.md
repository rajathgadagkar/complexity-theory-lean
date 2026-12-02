# The Razborov–Smolensky Theorem ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for Every Odd Prime $p$)

## Historical Context

Following Håstad's Switching Lemma (1986) for $\mathbf{AC}^0$, **Alexander A. Razborov** (1987, *"Lower Bounds on the Size of Bounded Depth Circuits over a Complete Basis with Logical Addition"*, Mathematical Notes 41(4), 333–338) and **Roman Smolensky** (1987, *"Algebraic Methods in the Theory of Lower Bounds for Boolean Circuit Complexity"*, STOC 1987, pp. 77–82) introduced the **probabilistic polynomial method** over finite fields $\mathbb{F}_p$. While Razborov proved $\mathrm{MAJ} \notin \mathbf{AC}^0[2]$ over $\mathbb{F}_2$, Smolensky proved that for every odd prime $p$, $\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ (and more generally $\mathrm{MOD}_q \notin \mathbf{AC}^0[p]$ for distinct primes $p \neq q$) by showing that low-degree polynomials over $\mathbb{F}_p$ cannot approximate $\mathrm{MOD}_2$ on more than a $\frac{1}{2} + o(1)$ fraction of $\{0, 1\}^n$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.RazborovSmolensky`), we generalize Theorem 31 ($\mathbb{F}_3$) to **arbitrary finite fields of odd characteristic** (`OddFinField F`, where $1 + 1 \neq 0$, covering every odd prime field $\mathbb{F}_p$ for $p = 3, 5, 7, \dots$):

1. **Random-Subset $\mathrm{OR}$-Gate Nonvanishing (`or_random_subset_nonvanishing`)**:
   Over ANY field `OddFinField F`, for any nonzero Boolean vector $x \in \{0, 1\}^m$, at least $2^{m - 1}$ out of $2^m$ random subsets $R \subseteq \{0, \dots, m - 1\}$ satisfy
   $$\sum_{i \in R} x_i \neq 0 \quad \text{in } \mathbb{F}.$$
   In $\mathbb{F}_p$, raising this random linear form to the $(p - 1)$-th power via Fermat's Little Theorem gives a degree-$(p - 1)$ probabilistic polynomial approximating $\mathrm{OR}_m$ with one-sided error $\le 1/2$.

2. **Sign-Hypercube Complement Identity (`monom_eq_parity_mul_compl`)**:
   Mapping $x \in \{0, 1\}^n$ to $y(x) \in \{+1, -1\}^n \subseteq \mathbb{F}^n$, every monomial $y_I(x)$ satisfies
   $$y_I(x) = \mathrm{PARITY}_n(x) \cdot y_{\overline{I}}(x)$$
   over every odd-characteristic field (`[propext]` only).

3. **Multilinear Multiplication on $\{-1, +1\}^n$ (`evalMPoly_polyMul`)**:
   Because $y_i^2 = 1$ on $\{-1, +1\}^n$, multiplying monomials corresponds to bitwise XOR of masks (`evalMonom_xorMask`), preserving degree subadditivity `maskWeight (xorMask I J) ≤ maskWeight I + maskWeight J`.

4. **Smolensky's General Degree-Reduction Theorem (`smolensky_prime_degree_reduction`)**:
   For ANY odd-characteristic field $\mathbb{F}$, if a degree-$\le d$ multilinear polynomial $Q$ agrees with $\mathrm{PARITY}_n$ on $S \subseteq \{0, 1\}^n$, then EVERY multilinear polynomial $P$ (of arbitrary degree $\le n$) is equivalent on $S$ to a polynomial $P'$ of degree at most $\lfloor n/2 \rfloor + d$.

## Proof Structure

1. **Random-Subset Nonvanishing**: Induction on $m$; at the first `true` coordinate, pairing `(false :: R')` and `(true :: R')` adds $1 \neq 0$ to the tail sum, guaranteeing at least one of the two sums is nonzero.
2. **Sign-Hypercube Algebra**: Direct induction on mask length proves `monom_eq_parity_mul_compl` and `evalMonom_xorMask`, from which `evalMPoly_polyMul` follows.
3. **Degree Reduction**: Any monomial $y_I$ with $|I| > \lfloor n/2 \rfloor$ has $|\overline{I}| \le \lfloor n/2 \rfloor$; replacing $y_I$ with $Q \cdot y_{\overline{I}}$ preserves evaluation on $S$ while keeping degree $\le \lfloor n/2 \rfloor + d$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/53-razborov-smolensky-modq-ac0p/Theorem.lean` (exit code 0, zero warnings).
