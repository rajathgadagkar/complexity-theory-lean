# Fagin's Theorem ($\mathbf{NP} = \mathbf{SO}\exists$: Descriptive Complexity)

## Historical Context

In 1974, **Ronald Fagin** proved *"Generalized First-Order Spectra and Polynomial-Time Recognizable Sets"*, founding **descriptive complexity theory**. Fagin's Theorem characterizes the complexity class $\mathbf{NP}$ purely in terms of logic without reference to Turing machines or time bounds: a property of finite structures is in $\mathbf{NP}$ if and only if it is definable in **existential second-order logic** ($\mathbf{SO}\exists$).

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.FaginTheorem`), we formalize first-order logic (`FOForm`) and existential second-order logic (`SOExistsForm`) over finite ordered structures `Fin N` (`1 ≤ N`) with an input predicate `inpFn : Fin N → Bool`, and prove both inclusions:

1. **Polynomial-Time Evaluation (`evalTime_poly_bound`, `so_exists_in_np`)**:
   For every `FOForm` $\varphi$ and $N \ge 1$,
   $$\varphi.\mathrm{evalTime}\,N \le (3N)^{\varphi.\mathrm{qdepth}},$$
   so verifying any existential second-order witness relation tuple runs in deterministic polynomial time ($\mathbf{SO}\exists \subseteq \mathbf{NP}$).

2. **Tableau Encoding & Fagin's Theorem (`faginFormula`, `fagin_np_iff_so_exists`)**:
   For every nondeterministic computation tableau specification `spec : NPTableauSpec` and input `inpFn : Fin N → Bool`,
   $$\mathrm{spec}.\mathrm{Accepts}\,h_N\,\mathrm{inpFn} \iff (\mathrm{faginFormula}\,\mathrm{spec}).\mathrm{eval}\,\mathrm{inpFn}.$$

## Proof Structure

1. **$\mathbf{SO}\exists \subseteq \mathbf{NP}$**: Structural induction on `FOForm` bounds `evalTime N` by $(3N)^{\mathrm{qdepth}}$.
2. **$\mathbf{NP} \subseteq \mathbf{SO}\exists$**: Given `spec` with alphabet size `alph`, `faginFormula spec` quantifies over `alph` binary relations $R_0, \dots, R_{\mathrm{alph}-1}$ encoding cell symbols $(t, j) \mapsto s$. First-order gadgets `foIsZero`, `foIsMax`, and `foIsSucc` enforce unique cell labeling, input initialization at $t = 0$, valid vertical transitions $t \to t+1$, and acceptance at $t = N - 1$.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/77-fagins-theorem-np-so/Theorem.lean` (exit code 0, zero warnings).
