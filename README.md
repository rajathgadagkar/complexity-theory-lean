# Formalized Complexity Theory in Lean 4

A modular, zero-dependency **Lean 4** library of machine-checked proofs in **computational complexity theory** and **computability theory**. Every theorem is formalized from first principles in pure Lean 4 (`leanprover/lean4:v4.36.0`) with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**, accompanied by historical context, a human-readable proof walkthrough, a kernel axiom audit, and a typeset LaTeX paper (`paper.tex` / `paper.pdf`).

## Verified Theorems

| # | Theorem | Lean 4 Proof | Walkthrough & History | Audit | Paper |
|---|---|---|---|---|---|
| 01 | **Undecidability of the Halting Problem** (Turing 1936, Cantor 1891, Post 1944) | [`Theorem.lean`](theorems/01-undecidability-of-halting/Theorem.lean) | [`proof.md`](theorems/01-undecidability-of-halting/proof.md) | [`audit.md`](theorems/01-undecidability-of-halting/audit.md) | [`paper.tex`](theorems/01-undecidability-of-halting/paper.tex) · [`paper.pdf`](theorems/01-undecidability-of-halting/paper.pdf) |
| 02 | **Implication Graph Characterization of 2-SAT** (Aspvall–Plass–Tarjan 1979) | [`Theorem.lean`](theorems/02-2sat-implication-graph/Theorem.lean) | [`proof.md`](theorems/02-2sat-implication-graph/proof.md) | [`audit.md`](theorems/02-2sat-implication-graph/audit.md) | [`paper.tex`](theorems/02-2sat-implication-graph/paper.tex) · [`paper.pdf`](theorems/02-2sat-implication-graph/paper.pdf) |
| 03 | **Vertex Cover–Independent Set Duality & $\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$** (Karp 1972) | [`Theorem.lean`](theorems/03-sat-indset-vertexcover-reductions/Theorem.lean) | [`proof.md`](theorems/03-sat-indset-vertexcover-reductions/proof.md) | [`audit.md`](theorems/03-sat-indset-vertexcover-reductions/audit.md) | [`paper.tex`](theorems/03-sat-indset-vertexcover-reductions/paper.tex) · [`paper.pdf`](theorems/03-sat-indset-vertexcover-reductions/paper.pdf) |
| 04 | **Savitch's Midpoint Reachability Recursion & $\mathbf{PSPACE} = \mathbf{NPSPACE}$** (Savitch 1970) | [`Theorem.lean`](theorems/04-savitch-midpoint-reachability/Theorem.lean) | [`proof.md`](theorems/04-savitch-midpoint-reachability/proof.md) | [`audit.md`](theorems/04-savitch-midpoint-reachability/audit.md) | [`paper.tex`](theorems/04-savitch-midpoint-reachability/paper.tex) · [`paper.pdf`](theorems/04-savitch-midpoint-reachability/paper.pdf) |
| 05 | **The Schwartz–Zippel Lemma** (DeMillo–Lipton 1978, Zippel 1979, Schwartz 1980) | [`Theorem.lean`](theorems/05-schwartz-zippel-lemma/Theorem.lean) | [`proof.md`](theorems/05-schwartz-zippel-lemma/proof.md) | [`audit.md`](theorems/05-schwartz-zippel-lemma/audit.md) | [`paper.tex`](theorems/05-schwartz-zippel-lemma/paper.tex) · [`paper.pdf`](theorems/05-schwartz-zippel-lemma/paper.pdf) |
| 06 | **Deterministic Communication Complexity: Rectangles, Fooling Sets & $D(\mathrm{EQ}_n) \ge n$** (Yao 1979) | [`Theorem.lean`](theorems/06-communication-complexity-fooling-sets/Theorem.lean) | [`proof.md`](theorems/06-communication-complexity-fooling-sets/proof.md) | [`audit.md`](theorems/06-communication-complexity-fooling-sets/audit.md) | [`paper.tex`](theorems/06-communication-complexity-fooling-sets/paper.tex) · [`paper.pdf`](theorems/06-communication-complexity-fooling-sets/paper.pdf) |
| 07 | **Deterministic Time Hierarchy Theorem & $\mathbf{P} \subsetneq \mathbf{EXP}$** (Hartmanis–Stearns 1965, Hennie–Stearns 1966) | [`Theorem.lean`](theorems/07-time-hierarchy-theorem/Theorem.lean) | [`proof.md`](theorems/07-time-hierarchy-theorem/proof.md) | [`audit.md`](theorems/07-time-hierarchy-theorem/audit.md) | [`paper.tex`](theorems/07-time-hierarchy-theorem/paper.tex) · [`paper.pdf`](theorems/07-time-hierarchy-theorem/paper.pdf) |
| 08 | **Space Hierarchy Theorem & $\mathbf{L} \subsetneq \mathbf{PSPACE}$** (Stearns–Hartmanis–Lewis 1965) | [`Theorem.lean`](theorems/08-space-hierarchy-theorem/Theorem.lean) | [`proof.md`](theorems/08-space-hierarchy-theorem/proof.md) | [`audit.md`](theorems/08-space-hierarchy-theorem/audit.md) | [`paper.tex`](theorems/08-space-hierarchy-theorem/paper.tex) · [`paper.pdf`](theorems/08-space-hierarchy-theorem/paper.pdf) |
| 09 | **Ladner's Theorem (Existence of $\mathbf{NP}$-Intermediate Languages)** (Ladner 1975) | [`Theorem.lean`](theorems/09-ladners-theorem/Theorem.lean) | [`proof.md`](theorems/09-ladners-theorem/proof.md) | [`audit.md`](theorems/09-ladners-theorem/audit.md) | [`paper.tex`](theorems/09-ladners-theorem/paper.tex) · [`paper.pdf`](theorems/09-ladners-theorem/paper.pdf) |
| 10 | **Immerman–Szelepcsényi Theorem (Inductive Counting & $\mathbf{NL} = \mathbf{coNL}$)** (Immerman 1988, Szelepcsényi 1988) | [`Theorem.lean`](theorems/10-immerman-szelepcsenyi-nl-conl/Theorem.lean) | [`proof.md`](theorems/10-immerman-szelepcsenyi-nl-conl/proof.md) | [`audit.md`](theorems/10-immerman-szelepcsenyi-nl-conl/audit.md) | [`paper.tex`](theorems/10-immerman-szelepcsenyi-nl-conl/paper.tex) · [`paper.pdf`](theorems/10-immerman-szelepcsenyi-nl-conl/paper.pdf) |

## Formalization Roadmap

Theorems are formalized incrementally, one self-contained module at a time:

### Computability, Time, Space & Structural Complexity
- [x] Undecidability of the Halting Problem & Post's Theorem (`01-undecidability-of-halting`)
- [x] 2-SAT Implication Graph Characterization (`02-2sat-implication-graph`)
- [x] Vertex Cover–Independent Set Duality & $\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$ (`03-sat-indset-vertexcover-reductions`)
- [x] Savitch's Midpoint Reachability & $\mathbf{PSPACE} = \mathbf{NPSPACE}$ (`04-savitch-midpoint-reachability`)
- [x] Deterministic Time Hierarchy Theorem ($\mathbf{DTIME}(f) \subsetneq \mathbf{DTIME}(g)$, $\mathbf{P} \subsetneq \mathbf{EXP}$) (`07-time-hierarchy-theorem`)
- [x] Space Hierarchy Theorem ($\mathbf{DSPACE}(f) \subsetneq \mathbf{DSPACE}(g)$, $\mathbf{L} \subsetneq \mathbf{PSPACE}$) (`08-space-hierarchy-theorem`)
- [ ] Cook–Levin Theorem ($\mathrm{SAT}$ and $\mathrm{3SAT}$ are $\mathbf{NP}$-complete)
- [x] Ladner's Theorem ($\mathbf{P} \neq \mathbf{NP} \implies \mathbf{NPI} \neq \emptyset$ via delayed diagonalization) (`09-ladners-theorem`)
- [x] Immerman–Szelepcsényi Theorem ($\mathbf{NL} = \mathbf{coNL}$ via inductive counting) (`10-immerman-szelepcsenyi-nl-conl`)
- [ ] $\mathrm{TQBF}$ is $\mathbf{PSPACE}$-complete & Tree Evaluation space recursion
- [ ] Baker–Gill–Solovay Theorem ($\mathbf{P}$ vs. $\mathbf{NP}$ relative to oracles)
- [ ] Mahaney's Theorem (sparse $\mathbf{NP}$-hard sets imply $\mathbf{P} = \mathbf{NP}$)
- [ ] $\mathbf{P/poly}$ equals polynomial-time Turing reducibility to sparse sets

### Circuit Complexity & Non-Uniformity
- [ ] Shannon Counting Lower Bound & Circuit Size Hierarchy ($\mathbf{SIZE}(n^c) \subsetneq \mathbf{SIZE}(n^{c+1})$)
- [ ] Weak & Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$) and $\mathbf{PSPACE} \subseteq \mathbf{P/poly} \implies \mathbf{PSPACE} = \mathbf{\Sigma_2^p}$
- [ ] Kannan's Theorem & Meyer's Theorem
- [ ] $\mathrm{CVP}$ is $\mathbf{P}$-complete & the class $\mathbf{NC}$
- [ ] Lower Bounds for Parity in Restricted Models: Depth-2 Circuits & Khrapchenko's Formula Bound
- [ ] Barrington's Theorem (bounded-width branching programs characterize $\mathbf{NC}^1$)
- [ ] $\mathrm{PARITY} \notin \mathbf{AC}^0$ (Håstad's Switching Lemma / Razborov–Smolensky)

### Randomness, Algebraic Methods, Interactive Proofs & PCPs
- [x] The Schwartz–Zippel Lemma (`05-schwartz-zippel-lemma`)
- [ ] Sipser–Gács–Lautemann Theorem ($\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$)
- [ ] Valiant–Vazirani Isolation Lemma
- [ ] Random Self-Reducibility of the Permanent (Lipton 1991)
- [ ] Graph Non-Isomorphism ($\mathrm{GNI} \in \mathbf{IP}$), $\mathbf{IP} \subseteq \mathbf{PSPACE}$, and Two-Prover $\mathbf{MIP} \subseteq \mathbf{NEXP}$
- [ ] Public Coins: Goldwasser–Sipser Protocol & $\mathrm{GNI} \in \mathbf{AM}$
- [ ] Zero-Knowledge Proofs for Graph Isomorphism and 3-Colouring
- [ ] Linearity Testing: The Blum–Luby–Rubinfeld (BLR) Test

### Average-Case & Communication Complexity
- [x] Deterministic Communication Complexity: Rectangles, Fooling Sets & $D(\mathrm{EQ}_n) \ge n$ (`06-communication-complexity-fooling-sets`)
- [ ] Deterministic Communication Complexity: Log-Rank Lower Bound
- [ ] Randomized Communication Complexity: Equality (Public vs. Private Coins) & Newman's Theorem
- [ ] Karchmer–Wigderson Games (Circuit Depth Equals Communication)
- [ ] Average-Case Basics: Levin's Definition of Average Polynomial Time
- [ ] Distributional Problems and Reductions: $\mathbf{DistNP}$ and Domination

## Repository Structure

```text
complexity-theory-lean/
├── .github/workflows/verify.yml   # GitHub Actions CI: Lean 4 typecheck, axiom audit & doc check
├── lean-toolchain                 # Pinned Lean 4 toolchain (leanprover/lean4:v4.36.0)
├── LICENSE                        # MIT License
├── README.md
└── theorems/
    └── NN-theorem-name/
        ├── Theorem.lean           # Zero-dependency Lean 4 formalization + #print axioms
        ├── proof.md               # Historical context, proof walkthrough & Lean mapping
        ├── audit.md               # Kernel axiom audit & integrity checklist
        ├── paper.tex              # LaTeX source for standalone paper
        └── paper.pdf              # Compiled PDF paper
```

## Local Verification

With Lean 4 (`elan`) installed, verify all theorem modules and inspect their axioms from the repository root:

```bash
for f in theorems/*/Theorem.lean; do
  echo "=== Verifying $f ==="
  lean "$f"
done
```

GitHub Actions automatically runs the exact same typecheck, rejects any `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` usage, and verifies that every theorem directory contains `Theorem.lean`, `proof.md`, `audit.md`, `paper.tex`, and `paper.pdf`.

## Repository Topics

`lean4` · `formal-verification` · `complexity-theory` · `computational-complexity` · `theorem-proving` · `theoretical-computer-science` · `halting-problem` · `2sat` · `np-completeness` · `savitch-theorem` · `schwartz-zippel` · `communication-complexity`

## Author & License

Maintained by **Rajath Gadagkar** (`rajathgadagkar@gmail.com`). Released under the [MIT License](LICENSE).
