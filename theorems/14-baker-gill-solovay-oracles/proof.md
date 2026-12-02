# Theorem 14: The Baker–Gill–Solovay Theorem (Relativization of $\mathbf{P}$ vs. $\mathbf{NP}$)

## Historical Context

In 1975, **Theodore Baker, John Gill, and Robert Solovay** published *"Relativizations of the $\mathcal{P} =? \mathcal{NP}$ question"* (*SIAM Journal on Computing* 4(4):431–442), establishing the first major **complexity-theoretic barrier** to resolving $\mathbf{P}$ vs. $\mathbf{NP}$.

Standard diagonalization arguments (such as Turing's undecidability proof and the Time and Space Hierarchy Theorems) treat Turing machines as black boxes—so they **relativize**: if a black-box proof showed $\mathbf{P} \neq \mathbf{NP}$ (or $\mathbf{P} = \mathbf{NP}$), the exact same proof would hold relative to *every* oracle $O$, yielding $\mathbf{P}^O \neq \mathbf{NP}^O$ (or $\mathbf{P}^O = \mathbf{NP}^O$) for all $O$. Baker, Gill, and Solovay proved that **both outcomes occur** for suitably chosen oracles:
1. There exists an oracle $A$ (any $\mathbf{PSPACE}$-complete language, such as $\mathrm{TQBF}$) with **$\mathbf{P}^A = \mathbf{NP}^A$**.
2. There exists an oracle $B$ (constructed by stage-by-stage diagonalization) with **$\mathbf{P}^B \neq \mathbf{NP}^B$**.

Consequently, no purely relativizing proof technique can ever settle $\mathbf{P}$ vs. $\mathbf{NP}$. This barrier set the stage for later non-relativizing techniques (arithmetization in $\mathbf{IP} = \mathbf{PSPACE}$ and PCPs) and subsequent meta-barriers (Razborov–Rudich natural proofs, 1994; Aaronson–Wigderson algebrization, 2008).

---

## Theorem Statements

1. **Collapsing Oracle (`exists_oracle_P_eq_NP`):**
   Given a $\mathbf{PSPACE}$-complete oracle $A$ (satisfying $\mathbf{PSPACE} \subseteq \mathbf{P}^A$ and $\mathbf{NP}^A \subseteq \mathbf{PSPACE}$), we have $\mathbf{P}^A = \mathbf{NP}^A = \mathbf{PSPACE}$.
2. **Unqueried String Lemma (`exists_unqueried_string`):**
   For any query list $Q$ with $|Q| < 2^n$, there exists $w \in \{0, 1\}^n$ with $w \notin Q$.
3. **Asymptotic Query Separation (`exists_len_exceeding_poly`):**
   For every degree $d$ and threshold $m$, there exists $n > m$ such that $n^d + d < 2^n$.
4. **Separating Oracle (`exists_oracle_P_ne_NP`):**
   For any enumeration `enum : Nat → PolyOracleTM` of deterministic polynomial-time oracle machines, the explicitly constructed stage-diagonalized oracle $B := \mathrm{bgsOracle}(\mathrm{enum})$ satisfies that **no** machine `enum i` decides the unary witness language
   $$L_B = \{1^n : \exists w \in \{0, 1\}^n,\; B(w) = \mathrm{true}\} \in \mathbf{NP}^B,$$
   hence **$\mathbf{P}^B \neq \mathbf{NP}^B$**.

---

## Proof Overview

- **Part 1 ($\mathbf{P}^A = \mathbf{NP}^A$):** Chains $\mathbf{P}^A \subseteq \mathbf{NP}^A \subseteq \mathbf{PSPACE} \subseteq \mathbf{P}^A$.
- **Part 2 ($\mathbf{P}^B \neq \mathbf{NP}^B$):** Constructs `bgsStage enum : Nat → Nat × (List Bool → Bool)` inductively:
  - At stage $i$, pick a fresh length $n_i > \mathrm{prevMax}_i$ with $n_i^{\deg(M_i)} + \deg(M_i) < 2^{n_i}$.
  - Simulate $M_i$ on $1^{n_i}$ with the partial oracle $B_i$, recording its query list $Q_i$.
  - Freeze all lengths up to $\max(n_i, \max_{q \in Q_i} |q|)$.
  - If $M_i^{B_i}(1^{n_i})$ accepts, leave all length-$n_i$ strings out of $B$ (so $1^{n_i} \notin L_B$).
  - If $M_i^{B_i}(1^{n_i})$ rejects, since $|Q_i| < 2^{n_i}$, pick an unqueried string $w^* \in \{0, 1\}^{n_i} \setminus Q_i$ and insert $w^*$ into $B$ (so $1^{n_i} \in L_B$).
  - Define the limit oracle $B(w) := (\mathrm{bgsStage}\;\mathrm{enum}\;|w|).2\;w$. Because $\mathrm{maxFrozen}_k \ge k$ strictly increases, $B$ agrees with $B_i$ on all queries in $Q_i$, so by oracle locality $M_i^B(1^{n_i}) = M_i^{B_i}(1^{n_i}) \neq L_B(1^{n_i})$ for every $i$.

---

## Lean 4 Formalization Mapping

| Mathematical Result | Lean 4 Declaration (`Theorem.lean`) |
|---|---|
| Collapsing Oracle ($\exists A, \mathbf{P}^A = \mathbf{NP}^A$) | `ComplexityTheory.BakerGillSolovay.exists_oracle_P_eq_NP` |
| Unqueried String Lemma | `ComplexityTheory.BakerGillSolovay.exists_unqueried_string` |
| Asymptotic Query Separation ($n^d + d < 2^n$) | `ComplexityTheory.BakerGillSolovay.exists_len_exceeding_poly` |
| Separating Oracle ($\exists B, \mathbf{P}^B \neq \mathbf{NP}^B$) | `ComplexityTheory.BakerGillSolovay.exists_oracle_P_ne_NP` |
