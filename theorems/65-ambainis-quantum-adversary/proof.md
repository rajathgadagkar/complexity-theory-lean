# Ambainis's Quantum Adversary Bound

## Historical Context

In 2000 (JCSS 2002), **Andris Ambainis** introduced the **Quantum Adversary Method** in *"Quantum Lower Bounds by Quantum Arguments"* (STOC 2000, pp. 636–643), providing a powerful complement to the Polynomial Method (Beals–Buhrman–Cleve–Mosca–de Wolf 1998, Theorem 42). Rather than bounding the degree of acceptance-probability polynomials, Ambainis tracks an inner-product **progress function** $W(t) = \sum_{(x, y) \in R} \langle \psi_x^t | \psi_y^t \rangle$ over a hard relation $R \subseteq f^{-1}(1) \times f^{-1}(0)$, proving tight $\Omega(\sqrt{n})$ and $\Omega(n^c)$ quantum query lower bounds for search, AND-OR trees, and graph properties.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.AmbainisAdversary`), we formalize the exact-integer Cauchy–Schwarz and progress-function core of Ambainis's Adversary Method:

1. **Exact Integer Cauchy–Schwarz (`cauchy_schwarz_int`)**:
   $\left(\sum_{v \in V} f(v) g(v)\right)^2 \le \left(\sum_{v \in V} f(v)^2\right)\left(\sum_{v \in V} g(v)^2\right)$.

2. **Telescoping Progress Bound (`ambainis_telescoping_bound`)**:
   If $W(t) - W(t + 1) \le \Delta$ for all $t$, then after $T$ queries $W(0) - W(T) \le T \cdot \Delta$.

3. **Ambainis's Quantum Adversary Lower Bound (`ambainis_adversary_lower_bound`)**:
   If $W(0) = |R|$, final distinguishing gives $\mathrm{num} \cdot W(T) \le \mathrm{den} \cdot |R|$ ($\mathrm{den} < \mathrm{num}$), and per-step Cauchy–Schwarz gives $M \cdot \Delta^2 \le C \cdot |R|^2$, then:
   $$(\mathrm{num} - \mathrm{den})^2 \cdot M \cdot |R|^2 \le \mathrm{num}^2 \cdot C \cdot T^2 \cdot |R|^2,$$
   yielding $T = \Omega(\sqrt{M})$.

4. **Concrete Quantum Search Lower Bound (`quantum_or_adversary_bound`)**:
   Instantiating with $|R| = n$, $M = n$, $C = 4$, $\mathrm{num} = 3$, $\mathrm{den} = 2$ proves $n \le 36 \cdot T^2$, i.e., $T(\mathrm{OR}_n) \ge \frac{1}{6}\sqrt{n} = \Omega(\sqrt{n})$!

## Proof Structure

1. **Cauchy–Schwarz**: Lagrange identity over `sumInt` proves `cauchy_schwarz_int`.
2. **Adversary Bound**: Squaring $(\mathrm{num} - \mathrm{den}) |R| \le \mathrm{num} \cdot T \cdot \Delta$, multiplying by $M$, and substituting $M \Delta^2 \le C |R|^2$ proves `ambainis_adversary_lower_bound`; canceling $n^2 > 0$ proves `quantum_or_adversary_bound`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/65-ambainis-quantum-adversary/Theorem.lean` (exit code 0, zero warnings).
