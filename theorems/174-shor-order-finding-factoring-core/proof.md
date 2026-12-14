# Proof of Theorem 174: Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core

## 1. Theorem Statements

1. **Order-to-Factoring Reduction (`shor_nontrivial_factor`)**: For $N \ge 2$ and even order $r = 2k$ with $a^{2k} \equiv 1 \pmod N$, $a^k 
ot\equiv 1 \pmod N$, and $a^k 
ot\equiv -1 \pmod N$, both $\gcd(a^k - 1, N)$ and $\gcd(a^k + 1, N)$ are strict nontrivial divisors of $N$ ($1 < g < N$ and $g \mid N$).
2. **Concrete Factoring of 15 (`shor_factor_15`)**: With $a = 7, r = 4$, $\gcd(7^2 - 1, 15) = 3$, $\gcd(7^2 + 1, 15) = 5$, and $3 \cdot 5 = 15$ (zero axioms).
3. **QFT Constructive Interference (`CommRing.qft_constructive_interference`)**: In any commutative ring $R$, whenever $\omega^k = 1$, $\sum_{j=0}^{M-1} (\omega^k)^j = M \cdot 1$.
4. **QFT Destructive Interference (`CommRing.qft_destructive_interference`)**: For any $M$-th root of unity ($\omega^M = 1$) and any frequency $k$, $(\omega^k - 1) \cdot \sum_{j=0}^{M-1} (\omega^k)^j = 0$.

## 2. Proof Architecture

- **Euclid's Lemma & Coprimality**: Proving `dvd_of_dvd_mul_of_coprime` from `Nat.gcd_mul_right` shows that $N \mid (a^k - 1)(a^k + 1)$ together with $N 
mid (a^k \pm 1)$ forces both $\gcd(a^k - 1, N)$ and $\gcd(a^k + 1, N)$ strictly between $1$ and $N$.
- **Geometric Telescoping in `CommRing`**: Proving `(r - 1) · geomSum r M = r^M - 1` by induction on $M$ yields exact QFT destructive cancellation for all $M$-th roots of unity using only `[propext]`.
