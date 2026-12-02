# PARITY Is Not in AC⁰ (Smolensky's Polynomial Method)

## Historical Context

In 1984, **Merrick Furst, James B. Saxe, and Michael Sipser** (and independently **Miklós Ajtai** in 1983) proved the first super-polynomial lower bound for constant-depth Boolean circuits: $\mathrm{PARITY} \notin \mathbf{AC}^0$, using the random restriction method to collapse deep circuits into shallow decision trees. **Johan Håstad** (1986) sharpened this via the **Switching Lemma**, establishing the essentially optimal exponential size lower bound $\exp(\Omega(n^{1/(d-1)}))$ for depth-$d$ circuits computing $\mathrm{PARITY}_n$.

A completely different, algebraic proof was pioneered by **Alexander A. Razborov** (1987) over $\mathbb{F}_2$ (proving $\mathrm{MAJ} \notin \mathbf{AC}^0[\oplus]$) and generalized by **Roman Smolensky** (1987) to arbitrary prime moduli $p$. Working over $\mathbb{F}_3$ (where $2 \neq 0$, so Boolean bits embed as signs $\{+1, -1\} \subseteq \mathbb{F}_3$ with $\mathrm{PARITY}_n(x) = \prod_{i=1}^n \tilde{x}_i$), Smolensky showed that every low-degree polynomial over $\mathbb{F}_3$ agrees with $\mathrm{PARITY}_n$ on at most $\sum_{k \le n/2 + d} \binom{n}{k}$ inputs. Combined with the Razborov–Smolensky randomized low-degree polynomial approximation of $\mathbf{AC}^0$ gates, this yields an exponential lower bound not only for $\mathbf{AC}^0$ but even for $\mathbf{AC}^0[3]$.

## Mathematical Statement

Let $\mathbb{F}_3 = \{0, 1, 2\}$ and encode each Boolean bit $b \in \{0, 1\}$ as a sign $\tilde{b} = (-1)^b \in \{+1, -1\} \subseteq \mathbb{F}_3$ (so $\tilde{b}^2 = 1$). Then $\mathrm{PARITY}_n(x) = \prod_{i=1}^n \tilde{x}_i$.

1. **Exact Multilinear Interpolation (`every_fn_is_poly`)**: Every function $f : \{0, 1\}^n \to \mathbb{F}_3$ is represented identically on $\{0, 1\}^n$ by a multilinear polynomial $P_f(x) = \sum_{I \subseteq [n]} c_I \prod_{i \in I} \tilde{x}_i$.
2. **Smolensky's Degree-Reduction Lemma (`smolensky_degree_reduction`)**: If a multilinear polynomial $p$ of degree $\le d$ over $\mathbb{F}_3$ agrees with $\mathrm{PARITY}_n$ on a subset $S \subseteq \{0, 1\}^n$, then every function $f : \{0, 1\}^n \to \mathbb{F}_3$ agrees on $S$ with some multilinear polynomial $q$ of degree $\le \lfloor n/2 \rfloor + d$.
3. **Smolensky's Agreement Bound (`smolensky_agreement_bound`)**: For any polynomial $p$ of degree $\le d$ over $\mathbb{F}_3$, the set $S = \{x \in \{0, 1\}^n : p(x) = \mathrm{PARITY}_n(x)\}$ satisfies
   $$|S| \le \sum_{k=0}^{\lfloor n/2 \rfloor + d} \binom{n}{k}.$$
4. **Probabilistic Polynomial Lower Bound (`parity_not_in_ac0`)**: If a function $f : \{0, 1\}^n \to \mathbb{F}_3$ admits a randomized degree-$d$ $\mathbb{F}_3$-polynomial approximation over a finite sample space $\Omega$ with pointwise agreement at least $m$ out of $|\Omega|$ trials, and $|\Omega| \cdot \sum_{k \le \lfloor n/2 \rfloor + d} \binom{n}{k} < 2^n \cdot m$, then $f \neq \mathrm{PARITY}_n$.

## Proof Structure

1. **Sign-Monomial Algebra (`monom_mul`, `monom_eq_parity_mul_compl`)**: On $\{+1, -1\}^n$, squaring cancels ($\tilde{x}_i^2 = 1$), so multiplying monomials $y_I \cdot y_J = y_{I \oplus J}$ (bitwise XOR of indicator masks). Taking complements gives $y_I(x) = \mathrm{PARITY}_n(x) \cdot y_{\overline{I}}(x)$.
2. **Interpolation over $\mathbb{F}_3$ (`every_fn_is_poly`)**: Because $2$ is invertible in $\mathbb{F}_3$ ($2^{-1} = 2$), the indicator polynomial $\delta_a(x) = 2^n \prod_{i=1}^n (1 + \tilde{a}_i \tilde{x}_i)$ evaluates to $1$ at $x = a$ and $0$ at all $x \neq a$. Summing $f(a)\delta_a(x)$ interpolates any $f : \{0, 1\}^n \to \mathbb{F}_3$.
3. **Degree Reduction (`smolensky_degree_reduction`)**: Given $f = \sum_I c_I y_I$, keep all monomials with $|I| \le \lfloor n/2 \rfloor$. For every monomial with $|I| > \lfloor n/2 \rfloor$, its complement has $|\overline{I}| \le \lfloor n/2 \rfloor$; substituting $y_I(x) = p(x) \cdot y_{\overline{I}}(x)$ on $S$ and reducing products $y_J \cdot y_{\overline{I}} = y_{J \oplus \overline{I}}$ produces a polynomial $q$ of degree at most $\lfloor n/2 \rfloor + d$ that agrees with $f$ on $S$.
4. **Dimension Counting (`smolensky_agreement_bound`)**: The evaluation map from the $3^{\mathrm{monomCount}(n, \lfloor n/2 \rfloor + d)}$ coefficient tuples of degree $\le \lfloor n/2 \rfloor + d$ to the $3^{|S|}$ value tuples on $S$ is surjective. By finite pigeonhole (`length_le_of_surj`), $3^{|S|} \le 3^{\mathrm{monomCount}(n, \lfloor n/2 \rfloor + d)}$, so $|S| \le \mathrm{monomCount}(n, \lfloor n/2 \rfloor + d)$.
5. **Averaging (`parity_not_in_ac0`)**: Double-counting agreements over $\Omega \times \{0, 1\}^n$ extracts a fixed random seed $r \in \Omega$ whose degree-$d$ polynomial agrees with $\mathrm{PARITY}_n$ on strictly more than $\mathrm{monomCount}(n, \lfloor n/2 \rfloor + d)$ inputs, contradicting `smolensky_agreement_bound`.

## Formalization Notes

- Formalized in pure Lean 4 (`v4.36.0`) with zero external dependencies (`Theorem.lean`).
- Uses `Z3 := Fin 3` with decidable ring identities, explicit hypercube enumeration `allVecs n`, and constructive finite pigeonhole counting.
