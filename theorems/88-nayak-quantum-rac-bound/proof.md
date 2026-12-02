# Nayak's Quantum Random Access Code (QRAC) Lower Bound

## Historical Context

In 1999, Ashwin Nayak (building on Ambainis, Nayak, Ta-Shma, and Vazirani 1999) proved the tight information-theoretic lower bound $m \ge (1 - H_2(p))\,n$ for any $(n, m, p)$-Quantum Random Access Code (QRAC) that encodes an $n$-bit string into $m$ qubits so that any single bit can be recovered with probability at least $p > 1/2$. This ruled out exponential quantum compression and matched Holevo's bound up to the binary entropy factor $1 - H_2(p)$.

## Proof Walkthrough

1. **Sequential Holevo–Pinsker Bound (`nayak_qrac_lower_bound`)**:
   By the chain rule for mutual information and Holevo's theorem, the sum of conditional bit-wise mutual informations $\sum_{i < n} I(X_i : Q \mid X_{<i})$ is bounded above by the $m$-qubit entropy ceiling $m$. By Pinsker's inequality, decoding bit $X_i$ with success probability $\ge \frac{1}{2} + \frac{\mathrm{num}}{\mathrm{den}}$ forces $I(X_i : Q \mid X_{<i}) \ge 2(\mathrm{num}/\mathrm{den})^2$, yielding $n \cdot 2\,\mathrm{num}^2 \le m \cdot \mathrm{den}^2$.

2. **Perfect QRAC Pigeonhole Bound (`perfect_qrac_lower_bound`)**:
   For $p = 1$, $2^n \le 2^m$ immediately implies $n \le m$.

3. **Helstrom / Parseval Bias Sum Bound (`nayak_bias_sum_bound`)**:
   In pure natural-number arithmetic, if $n$ orthogonal/uncorrelated binary queries satisfy $\mathrm{num} \cdot D \le \mathrm{bias}(i) \cdot \mathrm{den}$ and Parseval's trace ceiling $\sum_{i < n} \mathrm{bias}(i)^2 \le m D^2$, then $n \cdot \mathrm{num}^2 \le m \cdot \mathrm{den}^2$.

## Lean 4 Formalization Mapping

- `QRACInfoModel`, `sumRange_ge_const`, `nayak_qrac_lower_bound`: Sequential Holevo–Pinsker capacity lower bound (constructive: `[propext, Quot.sound]`).
- `perfect_qrac_lower_bound`: Exact $p = 1$ dimension lower bound $n \le m$.
- `nayak_bias_sum_bound`: Pure-`Nat` Parseval/Helstrom squared-bias lower bound (constructive: `[propext, Quot.sound]`).
