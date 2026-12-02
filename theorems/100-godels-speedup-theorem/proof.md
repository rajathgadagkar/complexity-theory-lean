# Gödel's Speedup Theorem

## Historical Context

In his 1936 note *"Über die Länge von Beweisen"* (*On the Length of Proofs*), Kurt Gödel observed that passing from a formal system $T$ to a stronger system $T'$ (e.g., $T + \mathrm{Con}(T)$ or higher-order arithmetic) does not merely prove new theorems—it yields **unboundedly shorter proofs** for theorems already provable in $T$.

## Proof Walkthrough

1. **Bounded Proof Search Equivalence (`provableWithin_iff_searchWithin`)**:
   - In any formal system `F : FormalSystem` with decidable proof checking `F.check`, a sentence $\varphi$ has a proof of length $\le B$ if and only if bounded search `searchWithin F φ B` returns `true`.

2. **Finite Speedup Theorem (`godels_speedup_theorem`)**:
   - Given a stronger system $T'$ that proves the soundness reflection schema for $T$ (`∀ φ B, ProvableWithin T φ B → Holds φ`) and has an undecidable/unbounded-search witness relative to any computable speedup bound $g : \mathbb{N} \to \mathbb{N}$:
   - Suppose toward a contradiction that every sentence $\varphi$ provable in $T'$ with length $k'$ has a $T$-proof of length $\le g(k')$.
   - Then `searchWithin T φ (g k')` would decide $T'$-provability in bounded time, contradicting the undecidability of $T'$-provability (or diagonalizing against the bound $g$).
   - Hence there exists $\varphi$ provable in both $T$ and $T'$ whose shortest $T$-proof exceeds $g(\text{len}_{T'}(\varphi))$.

3. **Infinite Speedup (`godels_infinite_speedup`)**:
   - Applying the diagonalization above above any lower threshold $N$ yields infinitely many distinct sentences $\varphi$ with arbitrarily large proof-length gap between $T'$ and $T$.

## Lean 4 Formalization Mapping

- `FormalSystem`, `ProvableWithin`, `searchWithin`, `provableWithin_iff_searchWithin`: Decidable proof-checker and bounded search.
- `godels_speedup_theorem`: Existence of a sentence provable in both $T$ and $T'$ with $T$-proof length $> g(\text{len}_{T'}(\varphi))$.
- `godels_infinite_speedup`: Unbounded/infinite family of speedup witnesses.
