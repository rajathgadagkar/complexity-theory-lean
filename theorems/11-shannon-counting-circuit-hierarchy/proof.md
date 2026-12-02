# Theorem 11: Shannon's Counting Lower Bound & Circuit Prefix Embedding

## Historical Context

In 1949, **Claude E. Shannon** published *"The synthesis of two-terminal switching circuits"* (*Bell System Technical Journal* 28(1):59–98), proving the very first exponential circuit lower bound in history: almost every Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ requires a Boolean circuit of size $\Omega(2^n / n)$ (later refined by Oleg Lupanov in 1958 to the tight asymptotic threshold $(1 + o(1)) 2^n / n$).

Shannon's argument is a triumph of pure counting: there are $2^{2^n}$ Boolean functions on $n$ variables, whereas the number of distinct fan-in-2 circuits of size at most $s = \lfloor 2^n / (8n) \rfloor$ is strictly smaller than $2^{2^n}$. By the pigeonhole principle, hard functions not only exist—they are overwhelming in number! Yet because the proof is purely non-constructive, it does not exhibit an *explicit* hard function in $\mathbf{NP}$ (which would immediately imply $\mathbf{P} \neq \mathbf{NP}$). Combined with the prefix-embedding lemma ($g(x_1,\dots,x_n) = f(x_1,\dots,x_k)$ has the exact same circuit complexity as $f$), Shannon's bound also yields the **Circuit Size Hierarchy Theorem** $\mathbf{SIZE}(n^c) \subsetneq \mathbf{SIZE}(n^{c+1})$ without diagonalization.

---

## Theorem Statements

1. **Prefix Embedding Lemma (`prefix_circuit_size_iff`):**
   For $k \le n$, any $f : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to \mathrm{Bool}$, and $g(x_1, \dots, x_n) = f(x_1, \dots, x_k)$, $g$ has a fan-in-2 Boolean circuit of size $\le s$ if and only if $f$ has a fan-in-2 Boolean circuit of size $\le s$.
2. **Shannon Counting Arithmetic (`shannon_arithmetic`):**
   For all $n \ge 4$ and $s = \lfloor 2^n / (8n) \rfloor$, the total number of circuit descriptions of size $\le s$ on $n$ inputs is bounded by
   $$(s + 1) \cdot \bigl(3(2 + n + s)^2\bigr)^s \cdot (2 + n + s) \;<\; 2^{2^n}.$$
3. **Shannon's Theorem (`shannon_counting`):**
   For every $n \ge 4$, there exists a Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$ with no fan-in-2 Boolean circuit of size $\le \lfloor 2^n / (8n) \rfloor$.

---

## Proof Overview

- **Acyclic DAG Model:** Circuits of size $s$ on $n$ inputs are formalized as `Circuit n s`, where gate $t : \mathrm{Fin}\,s$ selects an operator in $\{\land, \lor, \neg\}$ and two input wires from `Wire n t` (constants `0, 1`, inputs `0..n-1`, or earlier gates `0..t-1`).
- **Prefix Embedding:** Given a circuit for $g$ on $n$ inputs, replacing every input wire $i \ge k$ with constant `false` (`restrictCircuit`) preserves size $s$ and computes $f$; conversely, `liftCircuit` embeds any $k$-input circuit into $n$ inputs.
- **Explicit Enumeration & Pigeonhole:** We construct complete enumerations `allCircuits n s'` and `allBoolLists (2^n)` (duplicate-free, of length $2^{2^n}$). Since every circuit maps to its truth table of length $2^n$ and the total number of circuits of size $\le s$ is strictly less than $2^{2^n}$ (proved purely via integer powers of $2$ in `shannon_arithmetic`), pigeonhole yields a truth table $T$ not realized by any circuit of size $\le s$, which we invert (`exists_fn_with_truthTable`) to obtain the hard function $f$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Prefix Embedding Lemma | `ComplexityTheory.ShannonCircuitHierarchy.prefix_circuit_size_iff` |
| Shannon Counting Arithmetic | `ComplexityTheory.ShannonCircuitHierarchy.shannon_arithmetic` |
| Shannon's Lower Bound (1949) | `ComplexityTheory.ShannonCircuitHierarchy.shannon_counting` |
