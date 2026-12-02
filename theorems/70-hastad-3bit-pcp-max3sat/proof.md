# Håstad's 3-Bit PCP & Optimal $7/8$ Max-3SAT Inapproximability

## Historical Context

In 1997 (Journal of the ACM 2001, 2011 Gödel Prize), **Johan Håstad** proved in *"Some Optimal Inapproximability Results"* that fundamental $\mathbf{NP}$-hard optimization problems admit sharp, optimal approximation thresholds. In particular, every 3-SAT formula is $7/8$-satisfiable by a random assignment, and no polynomial-time algorithm can approximate Max-3SAT within $7/8 + \varepsilon$ for any $\varepsilon > 0$ unless $\mathbf{P} = \mathbf{NP}$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.Hastad3BitPCP`), we formalize the Long Code, 3-query parity test, $7/8$ random-assignment baseline, and the exact 3LIN-to-3SAT gap reduction constructively (zero `Classical.choice`):

1. **Long Code & 3-Query Parity Completeness (`longCode`, `hastadParityCheck`, `longCode_completeness`)**:
   For every dictator `longCode i` ($i < n$) and all $x, y \in \{0, 1\}^n$, $b \in \{0, 1\}$:
   $$f_i(x) \oplus f_i(y) \oplus f_i(x \oplus y \oplus b^n) = b.$$

2. **Exact $7/8$ Random-Assignment Baseline (`random_3sat_seven_eighths`)**:
   For every polarity triple $(p_1, p_2, p_3)$, **exactly 7 out of 8** assignments $(a, b, c) \in \{0, 1\}^3$ satisfy `(a ⊕ ¬p₁) ∨ (b ⊕ ¬p₂) ∨ (c ⊕ ¬p₃)`.

3. **3LIN-to-3SAT Gadget (`linEq4Clauses`, `linEq4Clauses_spec`, `total3SATClauses_eq`)**:
   Each 3LIN equation $x \oplus y \oplus z = b$ expands into 4 3-SAT clauses: all 4 are satisfied if $x \oplus y \oplus z = b$, and exactly 3 are satisfied otherwise. Hence across $m$ equations, `total3SATClauses eqs σ = 3 * m + total3LIN eqs σ`.

4. **Optimal $7/8$ Inapproximability Gap (`hastad_max3sat_seven_eighths_gap`)**:
   - **YES case** ($m - \varepsilon$ satisfied 3LIN equations): at least $4m - \varepsilon$ out of $4m$ 3SAT clauses are satisfied.
   - **NO case** ($2 \cdot \mathrm{total3LIN} \le m + 2\varepsilon$, i.e., $\le \frac{1}{2}m + \varepsilon$): at most $\frac{7}{8}(4m) + \varepsilon$ clauses are satisfied (`8 * total3SATClauses ≤ 7 * (4 * m) + 8 * eps`).

## Proof Structure

1. **Long Code**: Bitwise `getD` lemmas for `vxor` and `constVec` reduce `hastadParityCheck` to Boolean case analysis.
2. **Random $7/8$ & Gadget**: Exhaustive case splits (`cases ... <;> rfl`) establish `random_3sat_seven_eighths` and `linEq4Clauses_spec` with zero axioms.
3. **Gap Theorem**: Induction on the equation list proves `total3SATClauses_eq`, from which `omega` derives both the YES and NO gap bounds.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms** (and zero `Classical.choice`).
- Verified with `lean theorems/70-hastad-3bit-pcp-max3sat/Theorem.lean` (exit code 0, zero warnings).
