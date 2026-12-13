# Proof of Theorem 147: Frege vs. Extended Frege — Tseitin Extension Variables & Circuit Simulation

## 1. Theorem Statements

Let `PropForm` be propositional formulas over `Nat`-indexed variables, and let an **extension definition** `ExtDef` introduce a fresh variable `extVar` via the biconditional axiom `var extVar ↔ rhs`. A sequence `exts : List ExtDef` is valid above `b` (`ValidExtSeq b exts`) if each definition introduces a strictly increasing variable $\ge b$ whose RHS only references variables strictly smaller than its own `extVar`.

1. **Extended Frege Conservativity (`ef_conservativity`)**: For any base assignment $\sigma : \mathbb{N} \to \mathrm{Bool}$ and valid extension sequence `exts` above `b`, the canonical extension $\sigma' = \mathrm{extendAssign}(\sigma, \mathrm{exts})$ agrees with $\sigma$ on all original variables $< b$ and satisfies every extension axiom $e \leftrightarrow \varphi$ in `exts`.
2. **Soundness of Extended Frege over Frege (`ef_soundness_over_frege`)**: If every premise in $\Gamma$ and the target formula $\psi$ use only original variables $< b$, and $\Gamma \cup \mathrm{exts} \models \psi$, then $\Gamma \models \psi$.
3. **Linear-Size Tseitin Circuit Simulation (`tseitin_circuit_simulation`)**: Every acyclic Boolean circuit $C$ of $m$ gates (`NOT`, `AND`, `OR`) compiles via `compileCircuit` into a valid Tseitin extension sequence of exact length $m$ whose canonical extended assignment matches the circuit's wire-by-wire operational evaluation on every input $\sigma$.

## 2. Proof Architecture

- **Coincidence & Preservation (`eval_congr_below`, `extendAssign_agrees_below`)**: Formula evaluation depends only on variables strictly below its bound; since each extension variable in a valid sequence is strictly larger than all previous variables, extending $\sigma$ leaves all variables $< b$ unchanged.
- **Conservativity & Soundness**: Inducting along `exts`, when processing $d = (e \leftrightarrow \varphi)$, updating $\sigma$ at $e$ to $\mathrm{eval}(\sigma, \varphi)$ satisfies $e \leftrightarrow \varphi$, and subsequent extensions only touch variables $> e$, preserving both $e$ and all variables of $\varphi$. Thus every model of $\Gamma$ lifts to a model of $\Gamma \cup \mathrm{exts}$, yielding `ef_soundness_over_frege`.
- **Circuit Compilation**: Each gate at wire index $\mathrm{idx}$ compiles to a single `ExtDef` with `extVar := idx` and `rhs := g.toForm`, giving exact length $|C|$, acyclicity $\implies \mathrm{ValidExtSeq}$, and exact equality `extendAssign σ (compileCircuit n C) = evalCircuit σ n C`.
