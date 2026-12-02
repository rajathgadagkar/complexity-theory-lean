# Theorem 5: The Schwartz–Zippel Lemma (Polynomial Identity Testing)

## Historical Context

How do you test whether a huge arithmetic formula or circuit computes the identically zero polynomial when expanding it into monomials takes exponential time? The answer is one of the cornerstone results of randomized algorithms and algebraic complexity theory: the **Schwartz–Zippel Lemma**, independently discovered by **Richard A. DeMillo and Richard J. Lipton** (1978, *"A probabilistic remark on algebraic program testing"*, *Information Processing Letters* 7(4):193–195), **Richard Zippel** (1979, *"Probabilistic algorithms for sparse polynomials"*, *EUROSAM '79*, pp. 216–226), and **Jacob T. Schwartz** (1980, *"Fast probabilistic algorithms for verification of polynomial identities"*, *J. ACM* 27(4):701–717), with an even earlier precursor in Øystein Ore's 1922 root bound over finite fields.

The lemma gives the first polynomial-time **$\mathbf{coRP}$** algorithm for **Polynomial Identity Testing (PIT)**: evaluate the formula at a uniformly random point in $\{1, \dots, 2d\}^n$. Zero polynomials always evaluate to $0$, whereas any nonzero polynomial of total degree $\le d$ evaluates to $0$ with probability at most $1/2$. Remarkably, **Kabanets and Impagliazzo (2004)** proved that derandomizing PIT (placing PIT in $\mathbf{P}$) is tightly linked to proving super-polynomial arithmetic or Boolean circuit lower bounds—making Schwartz–Zippel a central bridge between randomness and lower bounds.

---

## Theorem Statements

1. **Univariate Root Bound (`univariate_root_bound`):**
   Every nonzero univariate polynomial $P \in \mathbb{Z}[x]$ of degree $\le d$ has at most $d$ roots in any duplicate-free finite set $S \subseteq \mathbb{Z}$.
2. **Schwartz–Zippel Lemma (`schwartz_zippel`):**
   Let $P(x_1, \dots, x_n) \in \mathbb{Z}[x_1, \dots, x_n]$ ($n \ge 1$) be a nonzero polynomial of total degree at most $d$, and let $S \subseteq \mathbb{Z}$ be a duplicate-free finite set. Then the number of roots of $P$ in the grid $S^n$ satisfies:
   $$\bigl|\{(r_1, \dots, r_n) \in S^n : P(r_1, \dots, r_n) = 0\}\bigr| \;\le\; d \cdot |S|^{n-1},$$
   equivalently $\Pr_{r \sim S^n}[P(r_1, \dots, r_n) = 0] \le d / |S|$.

---

## Proof Overview

### 1. Univariate Base Case via Ruffini Synthetic Division
We implement constructive **Ruffini synthetic division** (`ruffini r P`) over $\mathbb{Z}$, proving that for every $r \in \mathbb{Z}$ and every $x \in \mathbb{Z}$,
$$P(x) = (x - r) \cdot Q(x) + P(r),$$
where $\deg(Q) \le d - 1$ (`ruffini_degLe`) and $Q$ is nonzero whenever $P$ is nonzero and $P(r) = 0$ (`ruffini_nonzero_of_root`). Because $\mathbb{Z}$ is an integral domain (`Int.mul_eq_zero`), every root $r' \neq r$ of $P$ must be a root of $Q$. Induction on $d$ yields $\text{rootCount}_1(P, S) \le d$.

### 2. Multivariate Induction on $n$
Represent $n$-variable polynomials recursively as `MPoly 0 = Int` and `MPoly (n + 1) = List (MPoly n)`, viewing $P(x_0, \dots, x_n) = \sum_{j=0}^t x_0^j P_j(x_1, \dots, x_n)$ with $P_t \not\equiv 0$ (`leading_term`). Notice that $t \le d$ and $\deg(P_t) \le d - t$. Partition the tuples $r' \in S^n$ into two cases:
- **Bad $r'$ ($P_t(r') = 0$):** By the induction hypothesis on $P_t$, at most $(d - t)|S|^{n-1}$ tuples $r' \in S^n$ satisfy $P_t(r') = 0$. For each such $r'$, at most $|S|$ choices of $r_0 \in S$ yield a root—contributing at most $(d - t)|S|^n$ roots.
- **Good $r'$ ($P_t(r') \neq 0$):** Instantiating $r'$ produces a nonzero univariate polynomial in $x_0$ of degree $\le t$. By the univariate root bound, at most $t$ choices of $r_0 \in S$ yield a root—contributing at most $t \cdot |S|^n$ roots across all $r' \in S^n$.

Summing both contributions gives at most $(d - t)|S|^n + t|S|^n = d|S|^n$ roots in $S^{n+1}$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Ruffini Synthetic Division Identity | `ComplexityTheory.SchwartzZippel.ruffini_spec` |
| Univariate Root Bound over $\mathbb{Z}$ | `ComplexityTheory.SchwartzZippel.univariate_root_bound` |
| Leading Nonzero Term Extraction | `ComplexityTheory.SchwartzZippel.leading_term` |
| Grid Cardinality $|S^n| = |S|^n$ | `ComplexityTheory.SchwartzZippel.length_grid` |
| Schwartz–Zippel Lemma | `ComplexityTheory.SchwartzZippel.schwartz_zippel` |
