# Formalized Complexity Theory in Lean 4

A modular, zero-dependency **Lean 4** library of machine-checked proofs in **computational complexity theory** and **computability theory**. Every theorem is formalized from first principles in pure Lean 4 (`leanprover/lean4:v4.36.0`) with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**, accompanied by historical context, a human-readable proof walkthrough (`proof.md`), a kernel axiom audit (`audit.md`), and a typeset LaTeX paper (`paper.tex` / `paper.pdf`).

## Verified Theorems Index

| # | Theorem | Lean 4 Proof | Walkthrough & History | Audit | Paper |
|---|---|---|---|---|---|
| 01 | **Undecidability of the Halting Problem & Post's Theorem** (Turing 1936, Cantor 1891, Post 1944) | [`Theorem.lean`](theorems/01-undecidability-of-halting/Theorem.lean) | [`proof.md`](theorems/01-undecidability-of-halting/proof.md) | [`audit.md`](theorems/01-undecidability-of-halting/audit.md) | [`paper.tex`](theorems/01-undecidability-of-halting/paper.tex) · [`paper.pdf`](theorems/01-undecidability-of-halting/paper.pdf) |
| 02 | **Implication Graph Characterization of 2-SAT** (Aspvall–Plass–Tarjan 1979) | [`Theorem.lean`](theorems/02-2sat-implication-graph/Theorem.lean) | [`proof.md`](theorems/02-2sat-implication-graph/proof.md) | [`audit.md`](theorems/02-2sat-implication-graph/audit.md) | [`paper.tex`](theorems/02-2sat-implication-graph/paper.tex) · [`paper.pdf`](theorems/02-2sat-implication-graph/paper.pdf) |
| 03 | **Vertex Cover–Independent Set Duality & $\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$** (Karp 1972) | [`Theorem.lean`](theorems/03-sat-indset-vertexcover-reductions/Theorem.lean) | [`proof.md`](theorems/03-sat-indset-vertexcover-reductions/proof.md) | [`audit.md`](theorems/03-sat-indset-vertexcover-reductions/audit.md) | [`paper.tex`](theorems/03-sat-indset-vertexcover-reductions/paper.tex) · [`paper.pdf`](theorems/03-sat-indset-vertexcover-reductions/paper.pdf) |
| 04 | **Savitch's Midpoint Reachability Recursion & $\mathbf{PSPACE} = \mathbf{NPSPACE}$** (Savitch 1970) | [`Theorem.lean`](theorems/04-savitch-midpoint-reachability/Theorem.lean) | [`proof.md`](theorems/04-savitch-midpoint-reachability/proof.md) | [`audit.md`](theorems/04-savitch-midpoint-reachability/audit.md) | [`paper.tex`](theorems/04-savitch-midpoint-reachability/paper.tex) · [`paper.pdf`](theorems/04-savitch-midpoint-reachability/paper.pdf) |
| 05 | **The Schwartz–Zippel Lemma** (DeMillo–Lipton 1978, Zippel 1979, Schwartz 1980) | [`Theorem.lean`](theorems/05-schwartz-zippel-lemma/Theorem.lean) | [`proof.md`](theorems/05-schwartz-zippel-lemma/proof.md) | [`audit.md`](theorems/05-schwartz-zippel-lemma/audit.md) | [`paper.tex`](theorems/05-schwartz-zippel-lemma/paper.tex) · [`paper.pdf`](theorems/05-schwartz-zippel-lemma/paper.pdf) |
| 06 | **Deterministic Communication Complexity: Rectangles, Fooling Sets & $D(\mathrm{EQ}_n) \ge n$** (Yao 1979) | [`Theorem.lean`](theorems/06-communication-complexity-fooling-sets/Theorem.lean) | [`proof.md`](theorems/06-communication-complexity-fooling-sets/proof.md) | [`audit.md`](theorems/06-communication-complexity-fooling-sets/audit.md) | [`paper.tex`](theorems/06-communication-complexity-fooling-sets/paper.tex) · [`paper.pdf`](theorems/06-communication-complexity-fooling-sets/paper.pdf) |
| 07 | **Deterministic Time Hierarchy Theorem & $\mathbf{P} \subsetneq \mathbf{EXP}$** (Hartmanis–Stearns 1965, Hennie–Stearns 1966) | [`Theorem.lean`](theorems/07-time-hierarchy-theorem/Theorem.lean) | [`proof.md`](theorems/07-time-hierarchy-theorem/proof.md) | [`audit.md`](theorems/07-time-hierarchy-theorem/audit.md) | [`paper.tex`](theorems/07-time-hierarchy-theorem/paper.tex) · [`paper.pdf`](theorems/07-time-hierarchy-theorem/paper.pdf) |
| 08 | **Space Hierarchy Theorem & $\mathbf{L} \subsetneq \mathbf{PSPACE}$** (Stearns–Hartmanis–Lewis 1965) | [`Theorem.lean`](theorems/08-space-hierarchy-theorem/Theorem.lean) | [`proof.md`](theorems/08-space-hierarchy-theorem/proof.md) | [`audit.md`](theorems/08-space-hierarchy-theorem/audit.md) | [`paper.tex`](theorems/08-space-hierarchy-theorem/paper.tex) · [`paper.pdf`](theorems/08-space-hierarchy-theorem/paper.pdf) |
| 09 | **Ladner's Theorem (Existence of NP-Intermediate Languages)** (Ladner 1975) | [`Theorem.lean`](theorems/09-ladners-theorem/Theorem.lean) | [`proof.md`](theorems/09-ladners-theorem/proof.md) | [`audit.md`](theorems/09-ladners-theorem/audit.md) | [`paper.tex`](theorems/09-ladners-theorem/paper.tex) · [`paper.pdf`](theorems/09-ladners-theorem/paper.pdf) |
| 10 | **Immerman–Szelepcsényi Theorem (Inductive Counting & $\mathbf{NL} = \mathbf{coNL}$)** (Immerman 1988, Szelepcsényi 1988) | [`Theorem.lean`](theorems/10-immerman-szelepcsenyi-nl-conl/Theorem.lean) | [`proof.md`](theorems/10-immerman-szelepcsenyi-nl-conl/proof.md) | [`audit.md`](theorems/10-immerman-szelepcsenyi-nl-conl/audit.md) | [`paper.tex`](theorems/10-immerman-szelepcsenyi-nl-conl/paper.tex) · [`paper.pdf`](theorems/10-immerman-szelepcsenyi-nl-conl/paper.pdf) |
| 11 | **Shannon's Counting Lower Bound & Circuit Prefix Embedding** (Shannon 1949) | [`Theorem.lean`](theorems/11-shannon-counting-circuit-hierarchy/Theorem.lean) | [`proof.md`](theorems/11-shannon-counting-circuit-hierarchy/proof.md) | [`audit.md`](theorems/11-shannon-counting-circuit-hierarchy/audit.md) | [`paper.tex`](theorems/11-shannon-counting-circuit-hierarchy/paper.tex) · [`paper.pdf`](theorems/11-shannon-counting-circuit-hierarchy/paper.pdf) |
| 12 | **Weak Karp–Lipton Theorem (Decision-to-Search Self-Reduction for SAT)** (Karp–Lipton 1980) | [`Theorem.lean`](theorems/12-weak-karp-lipton/Theorem.lean) | [`proof.md`](theorems/12-weak-karp-lipton/proof.md) | [`audit.md`](theorems/12-weak-karp-lipton/audit.md) | [`paper.tex`](theorems/12-weak-karp-lipton/paper.tex) · [`paper.pdf`](theorems/12-weak-karp-lipton/paper.pdf) |
| 13 | **Karchmer–Wigderson Games (Formula Depth = Communication)** (Karchmer–Wigderson 1988) | [`Theorem.lean`](theorems/13-karchmer-wigderson-games/Theorem.lean) | [`proof.md`](theorems/13-karchmer-wigderson-games/proof.md) | [`audit.md`](theorems/13-karchmer-wigderson-games/audit.md) | [`paper.tex`](theorems/13-karchmer-wigderson-games/paper.tex) · [`paper.pdf`](theorems/13-karchmer-wigderson-games/paper.pdf) |
| 14 | **Baker–Gill–Solovay Theorem (Relativization of P vs. NP)** (Baker–Gill–Solovay 1975) | [`Theorem.lean`](theorems/14-baker-gill-solovay-oracles/Theorem.lean) | [`proof.md`](theorems/14-baker-gill-solovay-oracles/proof.md) | [`audit.md`](theorems/14-baker-gill-solovay-oracles/audit.md) | [`paper.tex`](theorems/14-baker-gill-solovay-oracles/paper.tex) · [`paper.pdf`](theorems/14-baker-gill-solovay-oracles/paper.pdf) |
| 15 | **Lower Bounds for Parity: Depth-2 Circuits & Khrapchenko's Formula Bound** (Khrapchenko 1971) | [`Theorem.lean`](theorems/15-parity-depth2-khrapchenko/Theorem.lean) | [`proof.md`](theorems/15-parity-depth2-khrapchenko/proof.md) | [`audit.md`](theorems/15-parity-depth2-khrapchenko/audit.md) | [`paper.tex`](theorems/15-parity-depth2-khrapchenko/paper.tex) · [`paper.pdf`](theorems/15-parity-depth2-khrapchenko/paper.pdf) |
| 16 | **$\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$** (Meyer / Berman–Hartmanis 1977) | [`Theorem.lean`](theorems/16-p-poly-eq-p-sparse/Theorem.lean) | [`proof.md`](theorems/16-p-poly-eq-p-sparse/proof.md) | [`audit.md`](theorems/16-p-poly-eq-p-sparse/audit.md) | [`paper.tex`](theorems/16-p-poly-eq-p-sparse/paper.tex) · [`paper.pdf`](theorems/16-p-poly-eq-p-sparse/paper.pdf) |
| 17 | **Sipser–Gács–Lautemann Theorem ($\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$)** (Sipser–Gács–Lautemann 1983) | [`Theorem.lean`](theorems/17-sipser-gacs-lautemann/Theorem.lean) | [`proof.md`](theorems/17-sipser-gacs-lautemann/proof.md) | [`audit.md`](theorems/17-sipser-gacs-lautemann/audit.md) | [`paper.tex`](theorems/17-sipser-gacs-lautemann/paper.tex) · [`paper.pdf`](theorems/17-sipser-gacs-lautemann/paper.pdf) |
| 18 | **Valiant–Vazirani Isolation Lemma** (Valiant–Vazirani 1986) | [`Theorem.lean`](theorems/18-valiant-vazirani-isolation/Theorem.lean) | [`proof.md`](theorems/18-valiant-vazirani-isolation/proof.md) | [`audit.md`](theorems/18-valiant-vazirani-isolation/audit.md) | [`paper.tex`](theorems/18-valiant-vazirani-isolation/paper.tex) · [`paper.pdf`](theorems/18-valiant-vazirani-isolation/paper.pdf) |
| 19 | **BLR Linearity Testing** (Blum–Luby–Rubinfeld 1990, Bellare et al. 1996) | [`Theorem.lean`](theorems/19-blr-linearity-testing/Theorem.lean) | [`proof.md`](theorems/19-blr-linearity-testing/proof.md) | [`audit.md`](theorems/19-blr-linearity-testing/audit.md) | [`paper.tex`](theorems/19-blr-linearity-testing/paper.tex) · [`paper.pdf`](theorems/19-blr-linearity-testing/paper.pdf) |
| 20 | **Barrington's Theorem (Width-5 Branching Programs = $\mathbf{NC}^1$)** (Barrington 1989) | [`Theorem.lean`](theorems/20-barringtons-theorem/Theorem.lean) | [`proof.md`](theorems/20-barringtons-theorem/proof.md) | [`audit.md`](theorems/20-barringtons-theorem/audit.md) | [`paper.tex`](theorems/20-barringtons-theorem/paper.tex) · [`paper.pdf`](theorems/20-barringtons-theorem/paper.pdf) |
| 21 | **Random Self-Reducibility of the Permanent** (Lipton 1991) | [`Theorem.lean`](theorems/21-permanent-random-self-reducibility/Theorem.lean) | [`proof.md`](theorems/21-permanent-random-self-reducibility/proof.md) | [`audit.md`](theorems/21-permanent-random-self-reducibility/audit.md) | [`paper.tex`](theorems/21-permanent-random-self-reducibility/paper.tex) · [`paper.pdf`](theorems/21-permanent-random-self-reducibility/paper.pdf) |
| 22 | **Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)** (Karp–Lipton 1980) | [`Theorem.lean`](theorems/22-full-karp-lipton/Theorem.lean) | [`proof.md`](theorems/22-full-karp-lipton/proof.md) | [`audit.md`](theorems/22-full-karp-lipton/audit.md) | [`paper.tex`](theorems/22-full-karp-lipton/paper.tex) · [`paper.pdf`](theorems/22-full-karp-lipton/paper.pdf) |
| 23 | **Kannan's Theorem & Meyer's Theorem** (Meyer 1980, Kannan 1982) | [`Theorem.lean`](theorems/23-kannan-and-meyer-theorems/Theorem.lean) | [`proof.md`](theorems/23-kannan-and-meyer-theorems/proof.md) | [`audit.md`](theorems/23-kannan-and-meyer-theorems/audit.md) | [`paper.tex`](theorems/23-kannan-and-meyer-theorems/paper.tex) · [`paper.pdf`](theorems/23-kannan-and-meyer-theorems/paper.pdf) |
| 24 | **Mahaney's Theorem (Sparse NP-Hard Sets $\implies \mathbf{P} = \mathbf{NP}$)** (Mahaney 1982) | [`Theorem.lean`](theorems/24-mahaneys-theorem/Theorem.lean) | [`proof.md`](theorems/24-mahaneys-theorem/proof.md) | [`audit.md`](theorems/24-mahaneys-theorem/audit.md) | [`paper.tex`](theorems/24-mahaneys-theorem/paper.tex) · [`paper.pdf`](theorems/24-mahaneys-theorem/paper.pdf) |
| 25 | **Deterministic Communication Complexity: Log-Rank Lower Bound** (Mehlhorn–Schmidt 1982) | [`Theorem.lean`](theorems/25-communication-log-rank/Theorem.lean) | [`proof.md`](theorems/25-communication-log-rank/proof.md) | [`audit.md`](theorems/25-communication-log-rank/audit.md) | [`paper.tex`](theorems/25-communication-log-rank/paper.tex) · [`paper.pdf`](theorems/25-communication-log-rank/paper.pdf) |
| 26 | **Randomized Communication Complexity: Equality & Newman's Theorem** (Yao 1979, Newman 1991) | [`Theorem.lean`](theorems/26-randomized-comm-newman/Theorem.lean) | [`proof.md`](theorems/26-randomized-comm-newman/proof.md) | [`audit.md`](theorems/26-randomized-comm-newman/audit.md) | [`paper.tex`](theorems/26-randomized-comm-newman/paper.tex) · [`paper.pdf`](theorems/26-randomized-comm-newman/paper.pdf) |
| 27 | **The Cook–Levin Theorem (SAT & 3SAT are NP-Complete)** (Cook 1971, Levin 1973) | [`Theorem.lean`](theorems/27-cook-levin-theorem/Theorem.lean) | [`proof.md`](theorems/27-cook-levin-theorem/proof.md) | [`audit.md`](theorems/27-cook-levin-theorem/audit.md) | [`paper.tex`](theorems/27-cook-levin-theorem/paper.tex) · [`paper.pdf`](theorems/27-cook-levin-theorem/paper.pdf) |
| 28 | **TQBF is PSPACE-Complete & Tree Evaluation Space Recursion** (Stockmeyer–Meyer 1973) | [`Theorem.lean`](theorems/28-tqbf-pspace-complete/Theorem.lean) | [`proof.md`](theorems/28-tqbf-pspace-complete/proof.md) | [`audit.md`](theorems/28-tqbf-pspace-complete/audit.md) | [`paper.tex`](theorems/28-tqbf-pspace-complete/paper.tex) · [`paper.pdf`](theorems/28-tqbf-pspace-complete/paper.pdf) |
| 29 | **CVP is P-Complete & the Class NC** (Ladner 1975, Borodin 1977, Pippenger 1979) | [`Theorem.lean`](theorems/29-cvp-p-complete-and-nc/Theorem.lean) | [`proof.md`](theorems/29-cvp-p-complete-and-nc/proof.md) | [`audit.md`](theorems/29-cvp-p-complete-and-nc/audit.md) | [`paper.tex`](theorems/29-cvp-p-complete-and-nc/paper.tex) · [`paper.pdf`](theorems/29-cvp-p-complete-and-nc/paper.pdf) |
| 30 | **Average-Case Complexity: Levin's Average-P, DistNP & Domination** (Levin 1986, Impagliazzo 1995) | [`Theorem.lean`](theorems/30-average-case-levin-distnp/Theorem.lean) | [`proof.md`](theorems/30-average-case-levin-distnp/proof.md) | [`audit.md`](theorems/30-average-case-levin-distnp/audit.md) | [`paper.tex`](theorems/30-average-case-levin-distnp/paper.tex) · [`paper.pdf`](theorems/30-average-case-levin-distnp/paper.pdf) |
| 31 | **$\mathrm{PARITY} \notin \mathbf{AC}^0$ (Smolensky's Polynomial Method over $\mathbb{F}_3$)** (Furst–Saxe–Sipser 1984, Razborov–Smolensky 1987) | [`Theorem.lean`](theorems/31-parity-not-in-ac0/Theorem.lean) | [`proof.md`](theorems/31-parity-not-in-ac0/proof.md) | [`audit.md`](theorems/31-parity-not-in-ac0/audit.md) | [`paper.tex`](theorems/31-parity-not-in-ac0/paper.tex) · [`paper.pdf`](theorems/31-parity-not-in-ac0/paper.pdf) |
| 32 | **Interactive Proofs: $\mathrm{GNI} \in \mathbf{IP}$, $\mathbf{IP} \subseteq \mathbf{PSPACE}$ & $\mathbf{MIP} \subseteq \mathbf{NEXP}$** (GMR 1985, GMW 1986, BGKW 1988) | [`Theorem.lean`](theorems/32-ip-gni-pspace-mip/Theorem.lean) | [`proof.md`](theorems/32-ip-gni-pspace-mip/proof.md) | [`audit.md`](theorems/32-ip-gni-pspace-mip/audit.md) | [`paper.tex`](theorems/32-ip-gni-pspace-mip/paper.tex) · [`paper.pdf`](theorems/32-ip-gni-pspace-mip/paper.pdf) |
| 33 | **Public Coins: Goldwasser–Sipser Set Lower-Bound Protocol & $\mathrm{GNI} \in \mathbf{AM}$** (Babai 1985, Goldwasser–Sipser 1986) | [`Theorem.lean`](theorems/33-goldwasser-sipser-gni-am/Theorem.lean) | [`proof.md`](theorems/33-goldwasser-sipser-gni-am/proof.md) | [`audit.md`](theorems/33-goldwasser-sipser-gni-am/audit.md) | [`paper.tex`](theorems/33-goldwasser-sipser-gni-am/paper.tex) · [`paper.pdf`](theorems/33-goldwasser-sipser-gni-am/paper.pdf) |
| 34 | **Zero-Knowledge Proofs for Graph Isomorphism (PZK) & 3-Colouring (CZK)** (GMR 1985, GMW 1986/1991) | [`Theorem.lean`](theorems/34-zero-knowledge-gi-3col/Theorem.lean) | [`proof.md`](theorems/34-zero-knowledge-gi-3col/proof.md) | [`audit.md`](theorems/34-zero-knowledge-gi-3col/audit.md) | [`paper.tex`](theorems/34-zero-knowledge-gi-3col/paper.tex) · [`paper.pdf`](theorems/34-zero-knowledge-gi-3col/paper.pdf) |
| 35 | **The Sum-Check Protocol & Shamir's Theorem ($\mathbf{IP} = \mathbf{PSPACE}$)** (LFKN 1990, Shamir 1992) | [`Theorem.lean`](theorems/35-sum-check-protocol-ip-pspace/Theorem.lean) | [`proof.md`](theorems/35-sum-check-protocol-ip-pspace/proof.md) | [`audit.md`](theorems/35-sum-check-protocol-ip-pspace/audit.md) | [`paper.tex`](theorems/35-sum-check-protocol-ip-pspace/paper.tex) · [`paper.pdf`](theorems/35-sum-check-protocol-ip-pspace/paper.pdf) |
| 36 | **Toda's Theorem: Modulus-Amplifying Polynomials & $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$** (Toda 1991) | [`Theorem.lean`](theorems/36-toda-polynomial-mod-amplification/Theorem.lean) | [`proof.md`](theorems/36-toda-polynomial-mod-amplification/proof.md) | [`audit.md`](theorems/36-toda-polynomial-mod-amplification/audit.md) | [`paper.tex`](theorems/36-toda-polynomial-mod-amplification/paper.tex) · [`paper.pdf`](theorems/36-toda-polynomial-mod-amplification/paper.pdf) |
| 37 | **Yao's Minimax Principle & Distributional Query Complexity** (von Neumann 1928, Yao 1977) | [`Theorem.lean`](theorems/37-yao-minimax-principle/Theorem.lean) | [`proof.md`](theorems/37-yao-minimax-principle/proof.md) | [`audit.md`](theorems/37-yao-minimax-principle/audit.md) | [`paper.tex`](theorems/37-yao-minimax-principle/paper.tex) · [`paper.pdf`](theorems/37-yao-minimax-principle/paper.pdf) |
| 38 | **The Razborov–Rudich Natural Proofs Barrier** (GGM 1986, Razborov–Rudich 1997) | [`Theorem.lean`](theorems/38-razborov-rudich-natural-proofs/Theorem.lean) | [`proof.md`](theorems/38-razborov-rudich-natural-proofs/proof.md) | [`audit.md`](theorems/38-razborov-rudich-natural-proofs/audit.md) | [`paper.tex`](theorems/38-razborov-rudich-natural-proofs/paper.tex) · [`paper.pdf`](theorems/38-razborov-rudich-natural-proofs/paper.pdf) |
| 39 | **The Exponential-Length Hadamard PCP ($\mathbf{NP} \subseteq \mathbf{PCP}(\mathrm{poly}(n), O(1))$)** (ALMSS 1992) | [`Theorem.lean`](theorems/39-hadamard-pcp/Theorem.lean) | [`proof.md`](theorems/39-hadamard-pcp/proof.md) | [`audit.md`](theorems/39-hadamard-pcp/audit.md) | [`paper.tex`](theorems/39-hadamard-pcp/paper.tex) · [`paper.pdf`](theorems/39-hadamard-pcp/paper.pdf) |
| 40 | **The Nisan–Wigderson PRG & Hardness vs. Randomness** (Yao 1982, Nisan–Wigderson 1994) | [`Theorem.lean`](theorems/40-nisan-wigderson-prg/Theorem.lean) | [`proof.md`](theorems/40-nisan-wigderson-prg/proof.md) | [`audit.md`](theorems/40-nisan-wigderson-prg/audit.md) | [`paper.tex`](theorems/40-nisan-wigderson-prg/paper.tex) · [`paper.pdf`](theorems/40-nisan-wigderson-prg/paper.pdf) |
| 41 | **Huang's Sensitivity Theorem ($s(f) \ge \sqrt{\deg(f)}$)** (Gotsman–Linial 1992, Huang 2019) | [`Theorem.lean`](theorems/41-huangs-sensitivity-theorem/Theorem.lean) | [`proof.md`](theorems/41-huangs-sensitivity-theorem/proof.md) | [`audit.md`](theorems/41-huangs-sensitivity-theorem/audit.md) | [`paper.tex`](theorems/41-huangs-sensitivity-theorem/paper.tex) · [`paper.pdf`](theorems/41-huangs-sensitivity-theorem/paper.pdf) |
| 42 | **The Polynomial Method in Query Complexity** (Nisan–Szegedy 1994, BBCMW 1998) | [`Theorem.lean`](theorems/42-polynomial-method-query-complexity/Theorem.lean) | [`proof.md`](theorems/42-polynomial-method-query-complexity/proof.md) | [`audit.md`](theorems/42-polynomial-method-query-complexity/audit.md) | [`paper.tex`](theorems/42-polynomial-method-query-complexity/paper.tex) · [`paper.pdf`](theorems/42-polynomial-method-query-complexity/paper.pdf) |
| 43 | **The Goldreich–Levin Hardcore Predicate Theorem** (Goldreich–Levin 1989) | [`Theorem.lean`](theorems/43-goldreich-levin-hardcore/Theorem.lean) | [`proof.md`](theorems/43-goldreich-levin-hardcore/proof.md) | [`audit.md`](theorems/43-goldreich-levin-hardcore/audit.md) | [`paper.tex`](theorems/43-goldreich-levin-hardcore/paper.tex) · [`paper.pdf`](theorems/43-goldreich-levin-hardcore/paper.pdf) |
| 44 | **The Erdős–Rado Sunflower Lemma & Monotone Approximation Framework** (Erdős–Rado 1960, Razborov 1985) | [`Theorem.lean`](theorems/44-sunflower-lemma-monotone-circuits/Theorem.lean) | [`proof.md`](theorems/44-sunflower-lemma-monotone-circuits/proof.md) | [`audit.md`](theorems/44-sunflower-lemma-monotone-circuits/audit.md) | [`paper.tex`](theorems/44-sunflower-lemma-monotone-circuits/paper.tex) · [`paper.pdf`](theorems/44-sunflower-lemma-monotone-circuits/paper.pdf) |
| 45 | **The Nondeterministic Time Hierarchy Theorem (Žák's Lazy Diagonalization)** (Cook 1973, Seiferas–Fischer–Meyer 1978, Žák 1983) | [`Theorem.lean`](theorems/45-nondeterministic-time-hierarchy/Theorem.lean) | [`proof.md`](theorems/45-nondeterministic-time-hierarchy/proof.md) | [`audit.md`](theorems/45-nondeterministic-time-hierarchy/audit.md) | [`paper.tex`](theorems/45-nondeterministic-time-hierarchy/paper.tex) · [`paper.pdf`](theorems/45-nondeterministic-time-hierarchy/paper.pdf) |
| 46 | **The Alon–Chung Expander Mixing Lemma & Random-Walk RP Amplification** (Alon–Chung 1988, AKS 1987) | [`Theorem.lean`](theorems/46-expander-mixing-lemma-rp/Theorem.lean) | [`proof.md`](theorems/46-expander-mixing-lemma-rp/proof.md) | [`audit.md`](theorems/46-expander-mixing-lemma-rp/audit.md) | [`paper.tex`](theorems/46-expander-mixing-lemma-rp/paper.tex) · [`paper.pdf`](theorems/46-expander-mixing-lemma-rp/paper.pdf) |
| 47 | **Håstad's Switching Lemma & Canonical Decision Trees** (Håstad 1986, Razborov 1995) | [`Theorem.lean`](theorems/47-hastad-switching-lemma/Theorem.lean) | [`proof.md`](theorems/47-hastad-switching-lemma/proof.md) | [`audit.md`](theorems/47-hastad-switching-lemma/audit.md) | [`paper.tex`](theorems/47-hastad-switching-lemma/paper.tex) · [`paper.pdf`](theorems/47-hastad-switching-lemma/paper.pdf) |
| 48 | **Low-Degree Testing & Local Self-Correction** (Rubinfeld–Sudan 1996, Arora–Sudan 1997) | [`Theorem.lean`](theorems/48-low-degree-testing-rubinfeld-sudan/Theorem.lean) | [`proof.md`](theorems/48-low-degree-testing-rubinfeld-sudan/proof.md) | [`audit.md`](theorems/48-low-degree-testing-rubinfeld-sudan/audit.md) | [`paper.tex`](theorems/48-low-degree-testing-rubinfeld-sudan/paper.tex) · [`paper.pdf`](theorems/48-low-degree-testing-rubinfeld-sudan/paper.pdf) |
| 49 | **Valiant's Theorem: Permanent, Cycle Covers & XOR Gadget Cancellation** (Valiant 1979, Ben-Dor–Halevi 1993) | [`Theorem.lean`](theorems/49-valiant-permanent-sharpp/Theorem.lean) | [`proof.md`](theorems/49-valiant-permanent-sharpp/proof.md) | [`audit.md`](theorems/49-valiant-permanent-sharpp/audit.md) | [`paper.tex`](theorems/49-valiant-permanent-sharpp/paper.tex) · [`paper.pdf`](theorems/49-valiant-permanent-sharpp/paper.pdf) |
| 50 | **Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification** (Impagliazzo 1995, Yao 1982) | [`Theorem.lean`](theorems/50-impagliazzo-hardcore-lemma/Theorem.lean) | [`proof.md`](theorems/50-impagliazzo-hardcore-lemma/proof.md) | [`audit.md`](theorems/50-impagliazzo-hardcore-lemma/audit.md) | [`paper.tex`](theorems/50-impagliazzo-hardcore-lemma/paper.tex) · [`paper.pdf`](theorems/50-impagliazzo-hardcore-lemma/paper.pdf) |
| 51 | **The Borodin–Trakhtenbrot Gap Theorem** (Trakhtenbrot 1964, Borodin 1972) | [`Theorem.lean`](theorems/51-borodin-trakhtenbrot-gap-theorem/Theorem.lean) | [`proof.md`](theorems/51-borodin-trakhtenbrot-gap-theorem/proof.md) | [`audit.md`](theorems/51-borodin-trakhtenbrot-gap-theorem/audit.md) | [`paper.tex`](theorems/51-borodin-trakhtenbrot-gap-theorem/paper.tex) · [`paper.pdf`](theorems/51-borodin-trakhtenbrot-gap-theorem/paper.pdf) |
| 52 | **Blum's Speedup Theorem** (Blum 1967) | [`Theorem.lean`](theorems/52-blum-speedup-theorem/Theorem.lean) | [`proof.md`](theorems/52-blum-speedup-theorem/proof.md) | [`audit.md`](theorems/52-blum-speedup-theorem/audit.md) | [`paper.tex`](theorems/52-blum-speedup-theorem/paper.tex) · [`paper.pdf`](theorems/52-blum-speedup-theorem/paper.pdf) |
| 53 | **The Razborov–Smolensky Theorem ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for Odd Primes)** (Razborov 1987, Smolensky 1987) | [`Theorem.lean`](theorems/53-razborov-smolensky-modq-ac0p/Theorem.lean) | [`proof.md`](theorems/53-razborov-smolensky-modq-ac0p/proof.md) | [`audit.md`](theorems/53-razborov-smolensky-modq-ac0p/audit.md) | [`paper.tex`](theorems/53-razborov-smolensky-modq-ac0p/paper.tex) · [`paper.pdf`](theorems/53-razborov-smolensky-modq-ac0p/paper.pdf) |
| 54 | **The Boppana–Håstad–Zachos Theorem ($\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)** (Boppana–Håstad–Zachos 1987, Schöning 1988) | [`Theorem.lean`](theorems/54-boppana-hastad-zachos-gi-ph/Theorem.lean) | [`proof.md`](theorems/54-boppana-hastad-zachos-gi-ph/proof.md) | [`audit.md`](theorems/54-boppana-hastad-zachos-gi-ph/audit.md) | [`paper.tex`](theorems/54-boppana-hastad-zachos-gi-ph/paper.tex) · [`paper.pdf`](theorems/54-boppana-hastad-zachos-gi-ph/paper.pdf) |
| 55 | **Fortnow's Time-Space Lower Bound for SAT** (Fortnow 1997/2000, Williams 2006) | [`Theorem.lean`](theorems/55-fortnow-time-space-sat/Theorem.lean) | [`proof.md`](theorems/55-fortnow-time-space-sat/proof.md) | [`audit.md`](theorems/55-fortnow-time-space-sat/audit.md) | [`paper.tex`](theorems/55-fortnow-time-space-sat/paper.tex) · [`paper.pdf`](theorems/55-fortnow-time-space-sat/paper.pdf) |
| 56 | **Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$)** (Adleman 1978) | [`Theorem.lean`](theorems/56-adlemans-theorem-bpp-ppoly/Theorem.lean) | [`proof.md`](theorems/56-adlemans-theorem-bpp-ppoly/proof.md) | [`audit.md`](theorems/56-adlemans-theorem-bpp-ppoly/audit.md) | [`paper.tex`](theorems/56-adlemans-theorem-bpp-ppoly/paper.tex) · [`paper.pdf`](theorems/56-adlemans-theorem-bpp-ppoly/paper.pdf) |
| 57 | **The Aaronson–Wigderson Algebrization Barrier** (Aaronson–Wigderson 2008/2009) | [`Theorem.lean`](theorems/57-aaronson-wigderson-algebrization/Theorem.lean) | [`proof.md`](theorems/57-aaronson-wigderson-algebrization/proof.md) | [`audit.md`](theorems/57-aaronson-wigderson-algebrization/audit.md) | [`paper.tex`](theorems/57-aaronson-wigderson-algebrization/paper.tex) · [`paper.pdf`](theorems/57-aaronson-wigderson-algebrization/paper.pdf) |
| 58 | **Dinur's PCP Gap Amplification Theorem** (Dinur 2006/2007) | [`Theorem.lean`](theorems/58-dinur-pcp-gap-amplification/Theorem.lean) | [`proof.md`](theorems/58-dinur-pcp-gap-amplification/proof.md) | [`audit.md`](theorems/58-dinur-pcp-gap-amplification/audit.md) | [`paper.tex`](theorems/58-dinur-pcp-gap-amplification/paper.tex) · [`paper.pdf`](theorems/58-dinur-pcp-gap-amplification/paper.pdf) |
| 59 | **Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$: Algorithms to Lower Bounds)** (Williams 2010/2011/2014) | [`Theorem.lean`](theorems/59-williams-nexp-not-in-acc0/Theorem.lean) | [`proof.md`](theorems/59-williams-nexp-not-in-acc0/proof.md) | [`audit.md`](theorems/59-williams-nexp-not-in-acc0/audit.md) | [`paper.tex`](theorems/59-williams-nexp-not-in-acc0/paper.tex) · [`paper.pdf`](theorems/59-williams-nexp-not-in-acc0/paper.pdf) |
| 60 | **Raz's Parallel Repetition Framework & Fortnow–Feige–Lovász Counterexample** (Fortnow 1989, Feige 1991, Raz 1995/1998) | [`Theorem.lean`](theorems/60-raz-parallel-repetition-core/Theorem.lean) | [`proof.md`](theorems/60-raz-parallel-repetition-core/proof.md) | [`audit.md`](theorems/60-raz-parallel-repetition-core/audit.md) | [`paper.tex`](theorems/60-raz-parallel-repetition-core/paper.tex) · [`paper.pdf`](theorems/60-raz-parallel-repetition-core/paper.pdf) |
| 61 | **Reingold's Theorem ($\mathrm{USTCON} \in \mathbf{L}$): Rotation Maps & Zig-Zag Product** (RVW 2000, Reingold 2005/2008) | [`Theorem.lean`](theorems/61-reingold-ustcon-in-l/Theorem.lean) | [`proof.md`](theorems/61-reingold-ustcon-in-l/proof.md) | [`audit.md`](theorems/61-reingold-ustcon-in-l/audit.md) | [`paper.tex`](theorems/61-reingold-ustcon-in-l/paper.tex) · [`paper.pdf`](theorems/61-reingold-ustcon-in-l/paper.pdf) |
| 62 | **Counting Complexity: #P Closure, $\mathbf{PP} = \mathbf{coPP}$ & $\mathbf{PP} \subseteq \mathbf{PSPACE}$** (Gill 1977, Valiant 1979) | [`Theorem.lean`](theorems/62-toda-valiant-counting-classes/Theorem.lean) | [`proof.md`](theorems/62-toda-valiant-counting-classes/proof.md) | [`audit.md`](theorems/62-toda-valiant-counting-classes/audit.md) | [`paper.tex`](theorems/62-toda-valiant-counting-classes/paper.tex) · [`paper.pdf`](theorems/62-toda-valiant-counting-classes/paper.pdf) |
| 63 | **Kolmogorov Complexity & the Incompressibility Method** (Kolmogorov 1965, Paul–Seiferas–Simon) | [`Theorem.lean`](theorems/63-kolmogorov-incompressibility/Theorem.lean) | [`proof.md`](theorems/63-kolmogorov-incompressibility/proof.md) | [`audit.md`](theorems/63-kolmogorov-incompressibility/audit.md) | [`paper.tex`](theorems/63-kolmogorov-incompressibility/paper.tex) · [`paper.pdf`](theorems/63-kolmogorov-incompressibility/paper.pdf) |
| 64 | **Yao's XOR Lemma (Hardness Amplification from Hardcore Sets)** (Yao 1982, GNW 1995, Impagliazzo 1995) | [`Theorem.lean`](theorems/64-yaos-xor-lemma/Theorem.lean) | [`proof.md`](theorems/64-yaos-xor-lemma/proof.md) | [`audit.md`](theorems/64-yaos-xor-lemma/audit.md) | [`paper.tex`](theorems/64-yaos-xor-lemma/paper.tex) · [`paper.pdf`](theorems/64-yaos-xor-lemma/paper.pdf) |
| 65 | **Ambainis's Quantum Adversary Bound** (Ambainis 2000/2002) | [`Theorem.lean`](theorems/65-ambainis-quantum-adversary/Theorem.lean) | [`proof.md`](theorems/65-ambainis-quantum-adversary/proof.md) | [`audit.md`](theorems/65-ambainis-quantum-adversary/audit.md) | [`paper.tex`](theorems/65-ambainis-quantum-adversary/paper.tex) · [`paper.pdf`](theorems/65-ambainis-quantum-adversary/paper.pdf) |
| 66 | **Sipser–Spielman Expander Codes (Linear-Time Decoding)** (Sipser–Spielman 1996) | [`Theorem.lean`](theorems/66-sipser-spielman-expander-codes/Theorem.lean) | [`proof.md`](theorems/66-sipser-spielman-expander-codes/proof.md) | [`audit.md`](theorems/66-sipser-spielman-expander-codes/audit.md) | [`paper.tex`](theorems/66-sipser-spielman-expander-codes/paper.tex) · [`paper.pdf`](theorems/66-sipser-spielman-expander-codes/paper.pdf) |
| 67 | **Rice's Theorem (Undecidability of Non-Trivial Semantic Properties)** (Rice 1953) | [`Theorem.lean`](theorems/67-rices-theorem/Theorem.lean) | [`proof.md`](theorems/67-rices-theorem/proof.md) | [`audit.md`](theorems/67-rices-theorem/audit.md) | [`paper.tex`](theorems/67-rices-theorem/paper.tex) · [`paper.pdf`](theorems/67-rices-theorem/paper.pdf) |
| 68 | **Spira's Formula Depth Balancing Theorem ($O(\log L)$ Depth)** (Spira 1971) | [`Theorem.lean`](theorems/68-spira-formula-balancing/Theorem.lean) | [`proof.md`](theorems/68-spira-formula-balancing/proof.md) | [`audit.md`](theorems/68-spira-formula-balancing/audit.md) | [`paper.tex`](theorems/68-spira-formula-balancing/paper.tex) · [`paper.pdf`](theorems/68-spira-formula-balancing/paper.pdf) |
| 69 | **Nisan's Space-Bounded PRG ($\mathbf{BPL} \subseteq \mathbf{DSPACE}(\log^2 n)$)** (Nisan 1990) | [`Theorem.lean`](theorems/69-nisan-space-prg/Theorem.lean) | [`proof.md`](theorems/69-nisan-space-prg/proof.md) | [`audit.md`](theorems/69-nisan-space-prg/audit.md) | [`paper.tex`](theorems/69-nisan-space-prg/paper.tex) · [`paper.pdf`](theorems/69-nisan-space-prg/paper.pdf) |
| 70 | **Håstad's 3-Bit PCP & Optimal 7/8 Max-3SAT Inapproximability** (Håstad 1997/2001) | [`Theorem.lean`](theorems/70-hastad-3bit-pcp-max3sat/Theorem.lean) | [`proof.md`](theorems/70-hastad-3bit-pcp-max3sat/proof.md) | [`audit.md`](theorems/70-hastad-3bit-pcp-max3sat/audit.md) | [`paper.tex`](theorems/70-hastad-3bit-pcp-max3sat/paper.tex) · [`paper.pdf`](theorems/70-hastad-3bit-pcp-max3sat/paper.pdf) |
| 71 | **Kleene's Recursion Theorem (Fixed-Point Theorem, Quines & Rice's Theorem)** (Kleene 1938) | [`Theorem.lean`](theorems/71-kleenes-recursion-theorem/Theorem.lean) | [`proof.md`](theorems/71-kleenes-recursion-theorem/proof.md) | [`audit.md`](theorems/71-kleenes-recursion-theorem/audit.md) | [`paper.tex`](theorems/71-kleenes-recursion-theorem/paper.tex) · [`paper.pdf`](theorems/71-kleenes-recursion-theorem/paper.pdf) |
| 72 | **The Myhill–Nerode Theorem (Exact Characterization of Regular Languages)** (Myhill 1957, Nerode 1958) | [`Theorem.lean`](theorems/72-myhill-nerode-theorem/Theorem.lean) | [`proof.md`](theorems/72-myhill-nerode-theorem/proof.md) | [`audit.md`](theorems/72-myhill-nerode-theorem/audit.md) | [`paper.tex`](theorems/72-myhill-nerode-theorem/paper.tex) · [`paper.pdf`](theorems/72-myhill-nerode-theorem/paper.pdf) |
| 73 | **Stockmeyer's Approximate Counting Theorem** (Stockmeyer 1983/1985) | [`Theorem.lean`](theorems/73-stockmeyer-approximate-counting/Theorem.lean) | [`proof.md`](theorems/73-stockmeyer-approximate-counting/proof.md) | [`audit.md`](theorems/73-stockmeyer-approximate-counting/audit.md) | [`paper.tex`](theorems/73-stockmeyer-approximate-counting/paper.tex) · [`paper.pdf`](theorems/73-stockmeyer-approximate-counting/paper.pdf) |
| 74 | **Ben-Sasson–Wigderson Resolution Width–Size Tradeoff** (Ben-Sasson–Wigderson 1999/2001) | [`Theorem.lean`](theorems/74-resolution-width-size-bsw/Theorem.lean) | [`proof.md`](theorems/74-resolution-width-size-bsw/proof.md) | [`audit.md`](theorems/74-resolution-width-size-bsw/audit.md) | [`paper.tex`](theorems/74-resolution-width-size-bsw/paper.tex) · [`paper.pdf`](theorems/74-resolution-width-size-bsw/paper.pdf) |
| 75 | **Haken's Resolution Lower Bound for $\mathrm{PHP}_n^{n+1}$** (Haken 1985) | [`Theorem.lean`](theorems/75-haken-php-resolution/Theorem.lean) | [`proof.md`](theorems/75-haken-php-resolution/proof.md) | [`audit.md`](theorems/75-haken-php-resolution/audit.md) | [`paper.tex`](theorems/75-haken-php-resolution/paper.tex) · [`paper.pdf`](theorems/75-haken-php-resolution/paper.pdf) |
| 76 | **BBBV $\Omega(\sqrt{N})$ Quantum Search Lower Bound** (BBBV 1997) | [`Theorem.lean`](theorems/76-bbbv-quantum-search-lower-bound/Theorem.lean) | [`proof.md`](theorems/76-bbbv-quantum-search-lower-bound/proof.md) | [`audit.md`](theorems/76-bbbv-quantum-search-lower-bound/audit.md) | [`paper.tex`](theorems/76-bbbv-quantum-search-lower-bound/paper.tex) · [`paper.pdf`](theorems/76-bbbv-quantum-search-lower-bound/paper.pdf) |
| 77 | **Fagin's Theorem ($\mathbf{NP} = \mathbf{SO}\exists$: Descriptive Complexity)** (Fagin 1974) | [`Theorem.lean`](theorems/77-fagins-theorem-np-so/Theorem.lean) | [`proof.md`](theorems/77-fagins-theorem-np-so/proof.md) | [`audit.md`](theorems/77-fagins-theorem-np-so/audit.md) | [`paper.tex`](theorems/77-fagins-theorem-np-so/paper.tex) · [`paper.pdf`](theorems/77-fagins-theorem-np-so/paper.pdf) |
| 78 | **Ehrenfeucht–Fraïssé Games & $\mathrm{EVEN} \notin \mathbf{FO}$** (Fraïssé 1954, Ehrenfeucht 1961) | [`Theorem.lean`](theorems/78-ehrenfeucht-fraisse-games/Theorem.lean) | [`proof.md`](theorems/78-ehrenfeucht-fraisse-games/proof.md) | [`audit.md`](theorems/78-ehrenfeucht-fraisse-games/audit.md) | [`paper.tex`](theorems/78-ehrenfeucht-fraisse-games/paper.tex) · [`paper.pdf`](theorems/78-ehrenfeucht-fraisse-games/paper.pdf) |
| 79 | **Razborov's Monotone Circuit Lower Bound for CLIQUE** (Razborov 1985, Alon–Boppana 1987) | [`Theorem.lean`](theorems/79-razborov-monotone-clique/Theorem.lean) | [`proof.md`](theorems/79-razborov-monotone-clique/proof.md) | [`audit.md`](theorems/79-razborov-monotone-clique/audit.md) | [`paper.tex`](theorems/79-razborov-monotone-clique/paper.tex) · [`paper.pdf`](theorems/79-razborov-monotone-clique/paper.pdf) |
| 80 | **Immerman–Vardi Theorem ($\mathbf{P} = \mathbf{FO}(\mathrm{LFP})$)** (Immerman 1982/1986, Vardi 1982) | [`Theorem.lean`](theorems/80-immerman-vardi-p-lfp/Theorem.lean) | [`proof.md`](theorems/80-immerman-vardi-p-lfp/proof.md) | [`audit.md`](theorems/80-immerman-vardi-p-lfp/audit.md) | [`paper.tex`](theorems/80-immerman-vardi-p-lfp/paper.tex) · [`paper.pdf`](theorems/80-immerman-vardi-p-lfp/paper.pdf) |
| 81 | **Alon–Matias–Szegedy (AMS) $F_2$ Streaming Sketch** (Alon–Matias–Szegedy 1996/1999) | [`Theorem.lean`](theorems/81-ams-f2-streaming-sketch/Theorem.lean) | [`proof.md`](theorems/81-ams-f2-streaming-sketch/proof.md) | [`audit.md`](theorems/81-ams-f2-streaming-sketch/audit.md) | [`paper.tex`](theorems/81-ams-f2-streaming-sketch/paper.tex) · [`paper.pdf`](theorems/81-ams-f2-streaming-sketch/paper.pdf) |
| 82 | **VSBR Algebraic Circuit Depth Reduction** (Valiant–Skyum–Berkowitz–Rackoff 1983) | [`Theorem.lean`](theorems/82-vsbr-depth-reduction/Theorem.lean) | [`proof.md`](theorems/82-vsbr-depth-reduction/proof.md) | [`audit.md`](theorems/82-vsbr-depth-reduction/audit.md) | [`paper.tex`](theorems/82-vsbr-depth-reduction/paper.tex) · [`paper.pdf`](theorems/82-vsbr-depth-reduction/paper.pdf) |
| 83 | **Gödel's First Incompleteness Theorem** (Gödel 1931, Rosser 1936) | [`Theorem.lean`](theorems/83-godels-first-incompleteness/Theorem.lean) | [`proof.md`](theorems/83-godels-first-incompleteness/proof.md) | [`audit.md`](theorems/83-godels-first-incompleteness/audit.md) | [`paper.tex`](theorems/83-godels-first-incompleteness/paper.tex) · [`paper.pdf`](theorems/83-godels-first-incompleteness/paper.pdf) |
| 84 | **Tarski's Undefinability of Truth** (Tarski 1936) | [`Theorem.lean`](theorems/84-tarskis-undefinability-of-truth/Theorem.lean) | [`proof.md`](theorems/84-tarskis-undefinability-of-truth/proof.md) | [`audit.md`](theorems/84-tarskis-undefinability-of-truth/audit.md) | [`paper.tex`](theorems/84-tarskis-undefinability-of-truth/paper.tex) · [`paper.pdf`](theorems/84-tarskis-undefinability-of-truth/paper.pdf) |
| 85 | **Chaitin's Incompleteness Theorem** (Chaitin 1971/1974) | [`Theorem.lean`](theorems/85-chaitins-incompleteness-theorem/Theorem.lean) | [`proof.md`](theorems/85-chaitins-incompleteness-theorem/proof.md) | [`audit.md`](theorems/85-chaitins-incompleteness-theorem/audit.md) | [`paper.tex`](theorems/85-chaitins-incompleteness-theorem/paper.tex) · [`paper.pdf`](theorems/85-chaitins-incompleteness-theorem/paper.pdf) |
| 86 | **Post's Arithmetical Hierarchy Theorem** (Kleene 1943, Post 1948) | [`Theorem.lean`](theorems/86-post-arithmetical-hierarchy/Theorem.lean) | [`proof.md`](theorems/86-post-arithmetical-hierarchy/proof.md) | [`audit.md`](theorems/86-post-arithmetical-hierarchy/audit.md) | [`paper.tex`](theorems/86-post-arithmetical-hierarchy/paper.tex) · [`paper.pdf`](theorems/86-post-arithmetical-hierarchy/paper.pdf) |
| 87 | **Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$)** (Aaronson 2005) | [`Theorem.lean`](theorems/87-aaronson-pp-postbqp/Theorem.lean) | [`proof.md`](theorems/87-aaronson-pp-postbqp/proof.md) | [`audit.md`](theorems/87-aaronson-pp-postbqp/audit.md) | [`paper.tex`](theorems/87-aaronson-pp-postbqp/paper.tex) · [`paper.pdf`](theorems/87-aaronson-pp-postbqp/paper.pdf) |
| 88 | **Nayak's Quantum Random Access Code Lower Bound** (Nayak 1999) | [`Theorem.lean`](theorems/88-nayak-quantum-rac-bound/Theorem.lean) | [`proof.md`](theorems/88-nayak-quantum-rac-bound/proof.md) | [`audit.md`](theorems/88-nayak-quantum-rac-bound/audit.md) | [`paper.tex`](theorems/88-nayak-quantum-rac-bound/paper.tex) · [`paper.pdf`](theorems/88-nayak-quantum-rac-bound/paper.pdf) |
| 89 | **Deutsch–Jozsa & Simon's Quantum Query Separations** (Deutsch–Jozsa 1992, Simon 1994) | [`Theorem.lean`](theorems/89-simon-deutsch-jozsa-separations/Theorem.lean) | [`proof.md`](theorems/89-simon-deutsch-jozsa-separations/proof.md) | [`audit.md`](theorems/89-simon-deutsch-jozsa-separations/audit.md) | [`paper.tex`](theorems/89-simon-deutsch-jozsa-separations/paper.tex) · [`paper.pdf`](theorems/89-simon-deutsch-jozsa-separations/paper.pdf) |
| 90 | **Tseitin Resolution Width Lower Bound** (Tseitin 1968, Urquhart 1987, BSW 2001) | [`Theorem.lean`](theorems/90-tseitin-resolution-width/Theorem.lean) | [`proof.md`](theorems/90-tseitin-resolution-width/proof.md) | [`audit.md`](theorems/90-tseitin-resolution-width/audit.md) | [`paper.tex`](theorems/90-tseitin-resolution-width/paper.tex) · [`paper.pdf`](theorems/90-tseitin-resolution-width/paper.pdf) |
| 91 | **Fortune's Theorem (Sparse coNP-Hard Sets)** (Fortune 1979) | [`Theorem.lean`](theorems/91-fortunes-theorem-sparse-conp/Theorem.lean) | [`proof.md`](theorems/91-fortunes-theorem-sparse-conp/proof.md) | [`audit.md`](theorems/91-fortunes-theorem-sparse-conp/audit.md) | [`paper.tex`](theorems/91-fortunes-theorem-sparse-conp/paper.tex) · [`paper.pdf`](theorems/91-fortunes-theorem-sparse-conp/paper.pdf) |
| 92 | **Schöning's Low Hierarchy Theorem** (Schöning 1983) | [`Theorem.lean`](theorems/92-schonings-low-hierarchy/Theorem.lean) | [`proof.md`](theorems/92-schonings-low-hierarchy/proof.md) | [`audit.md`](theorems/92-schonings-low-hierarchy/audit.md) | [`paper.tex`](theorems/92-schonings-low-hierarchy/paper.tex) · [`paper.pdf`](theorems/92-schonings-low-hierarchy/paper.pdf) |
| 93 | **Grädel's Theorem ($\mathbf{NL} = \mathbf{SO}\text{-Krom}$)** (Grädel 1991/1992) | [`Theorem.lean`](theorems/93-gradels-theorem-nl-so-krom/Theorem.lean) | [`proof.md`](theorems/93-gradels-theorem-nl-so-krom/proof.md) | [`audit.md`](theorems/93-gradels-theorem-nl-so-krom/audit.md) | [`paper.tex`](theorems/93-gradels-theorem-nl-so-krom/paper.tex) · [`paper.pdf`](theorems/93-gradels-theorem-nl-so-krom/paper.pdf) |
| 94 | **The First-Order 0–1 Law on Random Graphs** (Glebskii et al. 1969, Fagin 1976) | [`Theorem.lean`](theorems/94-fo-zero-one-law-random-graphs/Theorem.lean) | [`proof.md`](theorems/94-fo-zero-one-law-random-graphs/proof.md) | [`audit.md`](theorems/94-fo-zero-one-law-random-graphs/audit.md) | [`paper.tex`](theorems/94-fo-zero-one-law-random-graphs/paper.tex) · [`paper.pdf`](theorems/94-fo-zero-one-law-random-graphs/paper.pdf) |
| 95 | **The Pumping Lemma (Regular & CFG) and Ogden's Lemma** (Rabin–Scott 1959, BPS 1961, Ogden 1968) | [`Theorem.lean`](theorems/95-pumping-and-ogdens-lemmas/Theorem.lean) | [`proof.md`](theorems/95-pumping-and-ogdens-lemmas/proof.md) | [`audit.md`](theorems/95-pumping-and-ogdens-lemmas/audit.md) | [`paper.tex`](theorems/95-pumping-and-ogdens-lemmas/paper.tex) · [`paper.pdf`](theorems/95-pumping-and-ogdens-lemmas/paper.pdf) |
| 96 | **The CYK Algorithm and Parikh's Theorem** (Cocke–Younger–Kasami 1967, Parikh 1966) | [`Theorem.lean`](theorems/96-cyk-and-parikhs-theorem/Theorem.lean) | [`proof.md`](theorems/96-cyk-and-parikhs-theorem/proof.md) | [`audit.md`](theorems/96-cyk-and-parikhs-theorem/audit.md) | [`paper.tex`](theorems/96-cyk-and-parikhs-theorem/paper.tex) · [`paper.pdf`](theorems/96-cyk-and-parikhs-theorem/paper.pdf) |
| 97 | **Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$** (Karp 1972, GJS 1976) | [`Theorem.lean`](theorems/97-karp-3sat-3col-hamcycle/Theorem.lean) | [`proof.md`](theorems/97-karp-3sat-3col-hamcycle/proof.md) | [`audit.md`](theorems/97-karp-3sat-3col-hamcycle/audit.md) | [`paper.tex`](theorems/97-karp-3sat-3col-hamcycle/paper.tex) · [`paper.pdf`](theorems/97-karp-3sat-3col-hamcycle/paper.pdf) |
| 98 | **Black–White Pebbling Games and Time–Space Tradeoffs** (Cook 1974, PTC 1977, GLT 1980) | [`Theorem.lean`](theorems/98-black-white-pebbling-tradeoffs/Theorem.lean) | [`proof.md`](theorems/98-black-white-pebbling-tradeoffs/proof.md) | [`audit.md`](theorems/98-black-white-pebbling-tradeoffs/audit.md) | [`paper.tex`](theorems/98-black-white-pebbling-tradeoffs/paper.tex) · [`paper.pdf`](theorems/98-black-white-pebbling-tradeoffs/paper.pdf) |
| 99 | **Pairwise-Independent Hitting Sets, Chebyshev & RP Amplification** (Chor–Goldreich 1989, Cohen–Wigderson 1989) | [`Theorem.lean`](theorems/99-pairwise-hitting-chebyshev/Theorem.lean) | [`proof.md`](theorems/99-pairwise-hitting-chebyshev/proof.md) | [`audit.md`](theorems/99-pairwise-hitting-chebyshev/audit.md) | [`paper.tex`](theorems/99-pairwise-hitting-chebyshev/paper.tex) · [`paper.pdf`](theorems/99-pairwise-hitting-chebyshev/paper.pdf) |
| 100 | **Gödel's Speedup Theorem** (Gödel 1936) | [`Theorem.lean`](theorems/100-godels-speedup-theorem/Theorem.lean) | [`proof.md`](theorems/100-godels-speedup-theorem/proof.md) | [`audit.md`](theorems/100-godels-speedup-theorem/audit.md) | [`paper.tex`](theorems/100-godels-speedup-theorem/paper.tex) · [`paper.pdf`](theorems/100-godels-speedup-theorem/paper.pdf) |
| 101 | **Schaefer's Dichotomy Theorem** (Schaefer 1978) | [`Theorem.lean`](theorems/101-schaefers-dichotomy-theorem/Theorem.lean) | [`proof.md`](theorems/101-schaefers-dichotomy-theorem/proof.md) | [`audit.md`](theorems/101-schaefers-dichotomy-theorem/audit.md) | [`paper.tex`](theorems/101-schaefers-dichotomy-theorem/paper.tex) · [`paper.pdf`](theorems/101-schaefers-dichotomy-theorem/paper.pdf) |
| 102 | **Berman–Hartmanis Padding Lemma & Isomorphism Theorem** (Berman–Hartmanis 1977) | [`Theorem.lean`](theorems/102-berman-hartmanis-isomorphism/Theorem.lean) | [`proof.md`](theorems/102-berman-hartmanis-isomorphism/proof.md) | [`audit.md`](theorems/102-berman-hartmanis-isomorphism/audit.md) | [`paper.tex`](theorems/102-berman-hartmanis-isomorphism/paper.tex) · [`paper.pdf`](theorems/102-berman-hartmanis-isomorphism/paper.pdf) |
| 103 | **Fine-Grained Complexity: $\mathrm{SETH} \implies \mathrm{OVH}$ & Sparsification Core** (IP 2001, Williams 2005) | [`Theorem.lean`](theorems/103-seth-orthogonal-vectors-sparsification/Theorem.lean) | [`proof.md`](theorems/103-seth-orthogonal-vectors-sparsification/proof.md) | [`audit.md`](theorems/103-seth-orthogonal-vectors-sparsification/audit.md) | [`paper.tex`](theorems/103-seth-orthogonal-vectors-sparsification/paper.tex) · [`paper.pdf`](theorems/103-seth-orthogonal-vectors-sparsification/paper.pdf) |
| 104 | **Chandra–Kozen–Stockmeyer Theorem ($\mathbf{AP} = \mathbf{PSPACE}$, $\mathbf{AL} = \mathbf{P}$)** (CKS 1981) | [`Theorem.lean`](theorems/104-chandra-kozen-stockmeyer-alternation/Theorem.lean) | [`proof.md`](theorems/104-chandra-kozen-stockmeyer-alternation/proof.md) | [`audit.md`](theorems/104-chandra-kozen-stockmeyer-alternation/audit.md) | [`paper.tex`](theorems/104-chandra-kozen-stockmeyer-alternation/paper.tex) · [`paper.pdf`](theorems/104-chandra-kozen-stockmeyer-alternation/paper.pdf) |
| 105 | **Downey–Fellows Parameterized Complexity: $\mathbf{FPT} \iff$ Kernelization & Buss's Kernel** (DF 1995, Buss 1993) | [`Theorem.lean`](theorems/105-downey-fellows-fpt-kernelization/Theorem.lean) | [`proof.md`](theorems/105-downey-fellows-fpt-kernelization/proof.md) | [`audit.md`](theorems/105-downey-fellows-fpt-kernelization/audit.md) | [`paper.tex`](theorems/105-downey-fellows-fpt-kernelization/paper.tex) · [`paper.pdf`](theorems/105-downey-fellows-fpt-kernelization/paper.pdf) |
| 106 | **Fourier Analysis on the Boolean Cube: Parseval, Plancherel & Total Influence** (KKL 1988, O'Donnell) | [`Theorem.lean`](theorems/106-boolean-fourier-parseval-influence/Theorem.lean) | [`proof.md`](theorems/106-boolean-fourier-parseval-influence/proof.md) | [`audit.md`](theorems/106-boolean-fourier-parseval-influence/audit.md) | [`paper.tex`](theorems/106-boolean-fourier-parseval-influence/paper.tex) · [`paper.pdf`](theorems/106-boolean-fourier-parseval-influence/paper.pdf) |
| 107 | **Low-Degree Fourier Concentration & Junta Characterization** (LMN 1993, Friedgut 1998) | [`Theorem.lean`](theorems/107-fourier-concentration-junta/Theorem.lean) | [`proof.md`](theorems/107-fourier-concentration-junta/proof.md) | [`audit.md`](theorems/107-fourier-concentration-junta/audit.md) | [`paper.tex`](theorems/107-fourier-concentration-junta/paper.tex) · [`paper.pdf`](theorems/107-fourier-concentration-junta/paper.pdf) |
| 108 | **Nisan–Szegedy Query Complexity: Sensitivity, Block Sensitivity & Certificates** (Nisan 1991, Nisan–Szegedy 1994) | [`Theorem.lean`](theorems/108-nisan-szegedy-degree-block-sensitivity/Theorem.lean) | [`proof.md`](theorems/108-nisan-szegedy-degree-block-sensitivity/proof.md) | [`audit.md`](theorems/108-nisan-szegedy-degree-block-sensitivity/audit.md) | [`paper.tex`](theorems/108-nisan-szegedy-degree-block-sensitivity/paper.tex) · [`paper.pdf`](theorems/108-nisan-szegedy-degree-block-sensitivity/paper.pdf) |
| 109 | **Nečiporuk's Formula Size Lower Bound** (Nečiporuk 1966) | [`Theorem.lean`](theorems/109-neciporuk-formula-lower-bound/Theorem.lean) | [`proof.md`](theorems/109-neciporuk-formula-lower-bound/proof.md) | [`audit.md`](theorems/109-neciporuk-formula-lower-bound/audit.md) | [`paper.tex`](theorems/109-neciporuk-formula-lower-bound/paper.tex) · [`paper.pdf`](theorems/109-neciporuk-formula-lower-bound/paper.pdf) |
| 110 | **Andreev's Formula Shrinkage & Universal Function Framework** (Subbotovskaya 1961, Andreev 1987) | [`Theorem.lean`](theorems/110-andreev-formula-shrinkage/Theorem.lean) | [`proof.md`](theorems/110-andreev-formula-shrinkage/proof.md) | [`audit.md`](theorems/110-andreev-formula-shrinkage/audit.md) | [`paper.tex`](theorems/110-andreev-formula-shrinkage/paper.tex) · [`paper.pdf`](theorems/110-andreev-formula-shrinkage/paper.pdf) |
| 111 | **Set Disjointness Communication Lower Bound ($\mathrm{DISJ}_n$)** (KS 1992, Razborov 1992) | [`Theorem.lean`](theorems/111-disjointness-communication-lower-bound/Theorem.lean) | [`proof.md`](theorems/111-disjointness-communication-lower-bound/proof.md) | [`audit.md`](theorems/111-disjointness-communication-lower-bound/audit.md) | [`paper.tex`](theorems/111-disjointness-communication-lower-bound/paper.tex) · [`paper.pdf`](theorems/111-disjointness-communication-lower-bound/paper.pdf) |
| 112 | **One-Way Communication Lower Bound for $\mathrm{INDEX}_n$ & Streaming Space Bound** (Ablayev 1996, KNR 1999) | [`Theorem.lean`](theorems/112-index-one-way-communication-streaming/Theorem.lean) | [`proof.md`](theorems/112-index-one-way-communication-streaming/proof.md) | [`audit.md`](theorems/112-index-one-way-communication-streaming/audit.md) | [`paper.tex`](theorems/112-index-one-way-communication-streaming/paper.tex) · [`paper.pdf`](theorems/112-index-one-way-communication-streaming/paper.pdf) |
| 113 | **Aho–Ullman–Yannakakis Theorem ($\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$)** (AUY 1983) | [`Theorem.lean`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/Theorem.lean) | [`proof.md`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/proof.md) | [`audit.md`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/audit.md) | [`paper.tex`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/paper.tex) · [`paper.pdf`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/paper.pdf) |
| 114 | **Nisan's Certificate Complexity Bound ($C(f) \le \mathrm{bs}(f) \cdot s(f)$)** (Nisan 1991) | [`Theorem.lean`](theorems/114-sensitivity-block-sensitivity-certificate/Theorem.lean) | [`proof.md`](theorems/114-sensitivity-block-sensitivity-certificate/proof.md) | [`audit.md`](theorems/114-sensitivity-block-sensitivity-certificate/audit.md) | [`paper.tex`](theorems/114-sensitivity-block-sensitivity-certificate/paper.tex) · [`paper.pdf`](theorems/114-sensitivity-block-sensitivity-certificate/paper.pdf) |
| 115 | **Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution** (Krajíček 1997, Pudlák 1997) | [`Theorem.lean`](theorems/115-feasible-interpolation-resolution/Theorem.lean) | [`proof.md`](theorems/115-feasible-interpolation-resolution/proof.md) | [`audit.md`](theorems/115-feasible-interpolation-resolution/audit.md) | [`paper.tex`](theorems/115-feasible-interpolation-resolution/paper.tex) · [`paper.pdf`](theorems/115-feasible-interpolation-resolution/paper.pdf) |
| 116 | **Polynomial Calculus Degree Lower Bound Framework** (CEI 1996, Razborov 1998) | [`Theorem.lean`](theorems/116-polynomial-calculus-degree-lower-bound/Theorem.lean) | [`proof.md`](theorems/116-polynomial-calculus-degree-lower-bound/proof.md) | [`audit.md`](theorems/116-polynomial-calculus-degree-lower-bound/audit.md) | [`paper.tex`](theorems/116-polynomial-calculus-degree-lower-bound/paper.tex) · [`paper.pdf`](theorems/116-polynomial-calculus-degree-lower-bound/paper.pdf) |
| 117 | **The Cook–Reckhow Theorem (Propositional Proof Systems & $\mathbf{NP} = \mathbf{coNP}$)** (Cook–Reckhow 1979) | [`Theorem.lean`](theorems/117-cook-reckhow-theorem/Theorem.lean) | [`proof.md`](theorems/117-cook-reckhow-theorem/proof.md) | [`audit.md`](theorems/117-cook-reckhow-theorem/audit.md) | [`paper.tex`](theorems/117-cook-reckhow-theorem/paper.tex) · [`paper.pdf`](theorems/117-cook-reckhow-theorem/paper.pdf) |
| 118 | **The Baur–Strassen Theorem (Reverse-Mode AD & Partial Derivatives)** (Baur–Strassen 1983) | [`Theorem.lean`](theorems/118-baur-strassen-theorem/Theorem.lean) | [`proof.md`](theorems/118-baur-strassen-theorem/proof.md) | [`audit.md`](theorems/118-baur-strassen-theorem/audit.md) | [`paper.tex`](theorems/118-baur-strassen-theorem/paper.tex) · [`paper.pdf`](theorems/118-baur-strassen-theorem/paper.pdf) |
| 119 | **The Leftover Hash Lemma (Universal Hashing & $L_2$ Extraction)** (ILL 1989, Håstad et al. 1999) | [`Theorem.lean`](theorems/119-leftover-hash-lemma/Theorem.lean) | [`proof.md`](theorems/119-leftover-hash-lemma/proof.md) | [`audit.md`](theorems/119-leftover-hash-lemma/audit.md) | [`paper.tex`](theorems/119-leftover-hash-lemma/paper.tex) · [`paper.pdf`](theorems/119-leftover-hash-lemma/paper.pdf) |
| 120 | **Yao's Next-Bit Test Theorem** (Yao 1982) | [`Theorem.lean`](theorems/120-yaos-next-bit-test/Theorem.lean) | [`proof.md`](theorems/120-yaos-next-bit-test/proof.md) | [`audit.md`](theorems/120-yaos-next-bit-test/audit.md) | [`paper.tex`](theorems/120-yaos-next-bit-test/paper.tex) · [`paper.pdf`](theorems/120-yaos-next-bit-test/paper.pdf) |
| 121 | **Goldreich–Goldwasser–Micali (GGM) PRF Construction** (GGM 1986) | [`Theorem.lean`](theorems/121-ggm-prf-construction/Theorem.lean) | [`proof.md`](theorems/121-ggm-prf-construction/proof.md) | [`audit.md`](theorems/121-ggm-prf-construction/audit.md) | [`paper.tex`](theorems/121-ggm-prf-construction/paper.tex) · [`paper.pdf`](theorems/121-ggm-prf-construction/paper.pdf) |
| 122 | **PPAD End-of-the-Line & Sperner's Lemma Core** (Sperner 1928, Papadimitriou 1994) | [`Theorem.lean`](theorems/122-sperner-lemma-ppad/Theorem.lean) | [`proof.md`](theorems/122-sperner-lemma-ppad/proof.md) | [`audit.md`](theorems/122-sperner-lemma-ppad/audit.md) | [`paper.tex`](theorems/122-sperner-lemma-ppad/paper.tex) · [`paper.pdf`](theorems/122-sperner-lemma-ppad/paper.pdf) |
| 123 | **Grover's Algorithm: Reflection Dynamics & Zalka Optimality Core** (Grover 1996, Zalka 1999) | [`Theorem.lean`](theorems/123-grover-amplitude-recurrence/Theorem.lean) | [`proof.md`](theorems/123-grover-amplitude-recurrence/proof.md) | [`audit.md`](theorems/123-grover-amplitude-recurrence/audit.md) | [`paper.tex`](theorems/123-grover-amplitude-recurrence/paper.tex) · [`paper.pdf`](theorems/123-grover-amplitude-recurrence/paper.pdf) |
| 124 | **Holevo's Capacity Bound Core (Orthogonal State Packing & Unitary Invariance)** (Holevo 1973) | [`Theorem.lean`](theorems/124-holevo-quantum-communication-core/Theorem.lean) | [`proof.md`](theorems/124-holevo-quantum-communication-core/proof.md) | [`audit.md`](theorems/124-holevo-quantum-communication-core/audit.md) | [`paper.tex`](theorems/124-holevo-quantum-communication-core/paper.tex) · [`paper.pdf`](theorems/124-holevo-quantum-communication-core/paper.pdf) |
| 125 | **Post's Correspondence Problem ($\mathrm{MPCP} \le_m \mathrm{PCP}$ Reduction)** (Post 1946) | [`Theorem.lean`](theorems/125-post-correspondence-problem-undecidable/Theorem.lean) | [`proof.md`](theorems/125-post-correspondence-problem-undecidable/proof.md) | [`audit.md`](theorems/125-post-correspondence-problem-undecidable/audit.md) | [`paper.tex`](theorems/125-post-correspondence-problem-undecidable/paper.tex) · [`paper.pdf`](theorems/125-post-correspondence-problem-undecidable/paper.pdf) |
| 126 | **Kleene's Theorem (DFA ↔ Regular Expressions ↔ ε-NFA)** (Kleene 1956, Thompson 1968) | [`Theorem.lean`](theorems/126-kleenes-theorem-dfa-regex/Theorem.lean) | [`proof.md`](theorems/126-kleenes-theorem-dfa-regex/proof.md) | [`audit.md`](theorems/126-kleenes-theorem-dfa-regex/audit.md) | [`paper.tex`](theorems/126-kleenes-theorem-dfa-regex/paper.tex) · [`paper.pdf`](theorems/126-kleenes-theorem-dfa-regex/paper.pdf) |
| 127 | **Rabin–Scott Powerset Construction & 2ᵏ State Blowup** (Rabin–Scott 1959, Meyer–Fischer 1971) | [`Theorem.lean`](theorems/127-rabin-scott-powerset-nfa-dfa/Theorem.lean) | [`proof.md`](theorems/127-rabin-scott-powerset-nfa-dfa/proof.md) | [`audit.md`](theorems/127-rabin-scott-powerset-nfa-dfa/audit.md) | [`paper.tex`](theorems/127-rabin-scott-powerset-nfa-dfa/paper.tex) · [`paper.pdf`](theorems/127-rabin-scott-powerset-nfa-dfa/paper.pdf) |
| 128 | **Craig's Interpolation Theorem (Propositional Logic)** (Craig 1957) | [`Theorem.lean`](theorems/128-craigs-interpolation-theorem/Theorem.lean) | [`proof.md`](theorems/128-craigs-interpolation-theorem/proof.md) | [`audit.md`](theorems/128-craigs-interpolation-theorem/audit.md) | [`paper.tex`](theorems/128-craigs-interpolation-theorem/paper.tex) · [`paper.pdf`](theorems/128-craigs-interpolation-theorem/paper.pdf) |
| 129 | **Linear Speedup & Tape Compression Theorems** (Hartmanis–Stearns 1965) | [`Theorem.lean`](theorems/129-linear-speedup-tape-compression/Theorem.lean) | [`proof.md`](theorems/129-linear-speedup-tape-compression/proof.md) | [`audit.md`](theorems/129-linear-speedup-tape-compression/audit.md) | [`paper.tex`](theorems/129-linear-speedup-tape-compression/paper.tex) · [`paper.pdf`](theorems/129-linear-speedup-tape-compression/paper.pdf) |
| 130 | **Hopcroft–Paul–Valiant Theorem (DTIME(T) ⊆ DSPACE(T / log T) Pebbling Core)** (HPV 1977) | [`Theorem.lean`](theorems/130-hopcroft-paul-valiant-pebbling/Theorem.lean) | [`proof.md`](theorems/130-hopcroft-paul-valiant-pebbling/proof.md) | [`audit.md`](theorems/130-hopcroft-paul-valiant-pebbling/audit.md) | [`paper.tex`](theorems/130-hopcroft-paul-valiant-pebbling/paper.tex) · [`paper.pdf`](theorems/130-hopcroft-paul-valiant-pebbling/paper.pdf) |
| 131 | **PLS (Polynomial Local Search) & Local Max-Cut Existence** (JPY 1988, Schäffer–Yannakakis 1991) | [`Theorem.lean`](theorems/131-pls-local-search-complexity/Theorem.lean) | [`proof.md`](theorems/131-pls-local-search-complexity/proof.md) | [`audit.md`](theorems/131-pls-local-search-complexity/audit.md) | [`paper.tex`](theorems/131-pls-local-search-complexity/paper.tex) · [`paper.pdf`](theorems/131-pls-local-search-complexity/paper.pdf) |
| 132 | **Papadimitriou's TFNP Hierarchy (PPA, PPAD ⊆ PPA & PPP)** (Papadimitriou 1994) | [`Theorem.lean`](theorems/132-papadimitriou-tfnp-hierarchy/Theorem.lean) | [`proof.md`](theorems/132-papadimitriou-tfnp-hierarchy/proof.md) | [`audit.md`](theorems/132-papadimitriou-tfnp-hierarchy/audit.md) | [`paper.tex`](theorems/132-papadimitriou-tfnp-hierarchy/paper.tex) · [`paper.pdf`](theorems/132-papadimitriou-tfnp-hierarchy/paper.pdf) |
| 133 | **Approximation Algorithms & Gap-Producing Reductions (2-Approx VC, 1/2-Approx Max-Cut)** (Gavril 1974, Sahni–Gonzalez 1976) | [`Theorem.lean`](theorems/133-approximation-gap-reductions/Theorem.lean) | [`proof.md`](theorems/133-approximation-gap-reductions/proof.md) | [`audit.md`](theorems/133-approximation-gap-reductions/audit.md) | [`paper.tex`](theorems/133-approximation-gap-reductions/paper.tex) · [`paper.pdf`](theorems/133-approximation-gap-reductions/paper.pdf) |
| 134 | **Lupanov's Circuit Upper Bound Framework (Shannon Decomposition & Strip Partition)** (Shannon 1949, Lupanov 1958) | [`Theorem.lean`](theorems/134-lupanov-circuit-upper-bound/Theorem.lean) | [`proof.md`](theorems/134-lupanov-circuit-upper-bound/proof.md) | [`audit.md`](theorems/134-lupanov-circuit-upper-bound/audit.md) | [`paper.tex`](theorems/134-lupanov-circuit-upper-bound/paper.tex) · [`paper.pdf`](theorems/134-lupanov-circuit-upper-bound/paper.pdf) |
| 135 | **Bonami–Beckner Hypercontractivity (2,4)-Inequality** (Bonami 1970, Beckner 1975) | [`Theorem.lean`](theorems/135-bonami-beckner-hypercontractivity/Theorem.lean) | [`proof.md`](theorems/135-bonami-beckner-hypercontractivity/proof.md) | [`audit.md`](theorems/135-bonami-beckner-hypercontractivity/audit.md) | [`paper.tex`](theorems/135-bonami-beckner-hypercontractivity/paper.tex) · [`paper.pdf`](theorems/135-bonami-beckner-hypercontractivity/paper.pdf) |
| 136 | **Arrow's Impossibility Theorem & Kalai's Fourier Characterization** (Arrow 1950, Kalai 2002) | [`Theorem.lean`](theorems/136-arrows-impossibility-fourier/Theorem.lean) | [`proof.md`](theorems/136-arrows-impossibility-fourier/proof.md) | [`audit.md`](theorems/136-arrows-impossibility-fourier/audit.md) | [`paper.tex`](theorems/136-arrows-impossibility-fourier/paper.tex) · [`paper.pdf`](theorems/136-arrows-impossibility-fourier/paper.pdf) |
| 137 | **Strassen's Matrix Multiplication Algorithm (7 Recursive Products, O(n^log₂7))** (Strassen 1969) | [`Theorem.lean`](theorems/137-strassen-matrix-multiplication/Theorem.lean) | [`proof.md`](theorems/137-strassen-matrix-multiplication/proof.md) | [`audit.md`](theorems/137-strassen-matrix-multiplication/audit.md) | [`paper.tex`](theorems/137-strassen-matrix-multiplication/paper.tex) · [`paper.pdf`](theorems/137-strassen-matrix-multiplication/paper.pdf) |
| 138 | **Luby–Rackoff 3-Round Feistel PRP Construction** (Luby–Rackoff 1988) | [`Theorem.lean`](theorems/138-luby-rackoff-feistel-prp/Theorem.lean) | [`proof.md`](theorems/138-luby-rackoff-feistel-prp/proof.md) | [`audit.md`](theorems/138-luby-rackoff-feistel-prp/audit.md) | [`paper.tex`](theorems/138-luby-rackoff-feistel-prp/paper.tex) · [`paper.pdf`](theorems/138-luby-rackoff-feistel-prp/paper.pdf) |
| 139 | **Shamir's Threshold Secret Sharing (Reconstruction & Perfect Secrecy)** (Shamir 1979) | [`Theorem.lean`](theorems/139-shamir-secret-sharing/Theorem.lean) | [`proof.md`](theorems/139-shamir-secret-sharing/proof.md) | [`audit.md`](theorems/139-shamir-secret-sharing/audit.md) | [`paper.tex`](theorems/139-shamir-secret-sharing/paper.tex) · [`paper.pdf`](theorems/139-shamir-secret-sharing/paper.pdf) |
| 140 | **Singleton Bound, Unique Decoding Radius & Reed–Solomon MDS Codes** (Reed–Solomon 1960, Singleton 1964) | [`Theorem.lean`](theorems/140-reed-solomon-singleton-decoding/Theorem.lean) | [`proof.md`](theorems/140-reed-solomon-singleton-decoding/proof.md) | [`audit.md`](theorems/140-reed-solomon-singleton-decoding/audit.md) | [`paper.tex`](theorems/140-reed-solomon-singleton-decoding/paper.tex) · [`paper.pdf`](theorems/140-reed-solomon-singleton-decoding/paper.pdf) |
| 141 | **Discrete Cheeger Inequality (Spectral Gap ≤ 2h(G))** (Alon–Milman 1985, Alon 1986) | [`Theorem.lean`](theorems/141-discrete-cheeger-inequality/Theorem.lean) | [`proof.md`](theorems/141-discrete-cheeger-inequality/proof.md) | [`audit.md`](theorems/141-discrete-cheeger-inequality/audit.md) | [`paper.tex`](theorems/141-discrete-cheeger-inequality/paper.tex) · [`paper.pdf`](theorems/141-discrete-cheeger-inequality/paper.pdf) |
| 142 | **Babai's Round-Collapse Theorem (MA ⊆ AM)** (Babai 1985, Babai–Moran 1988) | [`Theorem.lean`](theorems/142-babai-am-round-collapse/Theorem.lean) | [`proof.md`](theorems/142-babai-am-round-collapse/proof.md) | [`audit.md`](theorems/142-babai-am-round-collapse/audit.md) | [`paper.tex`](theorems/142-babai-am-round-collapse/paper.tex) · [`paper.pdf`](theorems/142-babai-am-round-collapse/paper.pdf) |
| 143 | **Misra–Gries Heavy Hitters & Count–Min Streaming Sketch** (Misra–Gries 1982, Cormode–Muthukrishnan 2005) | [`Theorem.lean`](theorems/143-misra-gries-count-min-streaming/Theorem.lean) | [`proof.md`](theorems/143-misra-gries-count-min-streaming/proof.md) | [`audit.md`](theorems/143-misra-gries-count-min-streaming/audit.md) | [`paper.tex`](theorems/143-misra-gries-count-min-streaming/paper.tex) · [`paper.pdf`](theorems/143-misra-gries-count-min-streaming/paper.pdf) |
| 144 | **Lovász Local Lemma & Moser–Tardos Entropy Compression** (Erdős–Lovász 1975, Moser–Tardos 2010) | [`Theorem.lean`](theorems/144-lovasz-local-lemma-moser-tardos/Theorem.lean) | [`proof.md`](theorems/144-lovasz-local-lemma-moser-tardos/proof.md) | [`audit.md`](theorems/144-lovasz-local-lemma-moser-tardos/audit.md) | [`paper.tex`](theorems/144-lovasz-local-lemma-moser-tardos/paper.tex) · [`paper.pdf`](theorems/144-lovasz-local-lemma-moser-tardos/paper.pdf) |
| 145 | **Lindsey's Lemma & Inner Product (IP₂) Communication Lower Bound** (Lindsey 1964, Chor–Goldreich 1988) | [`Theorem.lean`](theorems/145-lindsey-lemma-ip-discrepancy/Theorem.lean) | [`proof.md`](theorems/145-lindsey-lemma-ip-discrepancy/proof.md) | [`audit.md`](theorems/145-lindsey-lemma-ip-discrepancy/audit.md) | [`paper.tex`](theorems/145-lindsey-lemma-ip-discrepancy/paper.tex) · [`paper.pdf`](theorems/145-lindsey-lemma-ip-discrepancy/paper.pdf) |
| 146 | **Cutting Planes Proof System & Polynomial-Size PHP Refutation** (Chvátal 1973, Cook–Coullard–Turán 1987) | [`Theorem.lean`](theorems/146-cutting-planes-chvatal-gomory/Theorem.lean) | [`proof.md`](theorems/146-cutting-planes-chvatal-gomory/proof.md) | [`audit.md`](theorems/146-cutting-planes-chvatal-gomory/audit.md) | [`paper.tex`](theorems/146-cutting-planes-chvatal-gomory/paper.tex) · [`paper.pdf`](theorems/146-cutting-planes-chvatal-gomory/paper.pdf) |
| 147 | **Extended Frege Conservativity & Tseitin Circuit Simulation** (Tseitin 1968, Cook–Reckhow 1979) | [`Theorem.lean`](theorems/147-frege-extended-frege-tseitin/Theorem.lean) | [`proof.md`](theorems/147-frege-extended-frege-tseitin/proof.md) | [`audit.md`](theorems/147-frege-extended-frege-tseitin/audit.md) | [`paper.tex`](theorems/147-frege-extended-frege-tseitin/paper.tex) · [`paper.pdf`](theorems/147-frege-extended-frege-tseitin/paper.pdf) |
| 148 | **Quantum No-Cloning Theorem & Exact Quantum Teleportation** (Wootters–Zurek 1982, Bennett et al. 1993) | [`Theorem.lean`](theorems/148-no-cloning-quantum-teleportation/Theorem.lean) | [`proof.md`](theorems/148-no-cloning-quantum-teleportation/proof.md) | [`audit.md`](theorems/148-no-cloning-quantum-teleportation/audit.md) | [`paper.tex`](theorems/148-no-cloning-quantum-teleportation/paper.tex) · [`paper.pdf`](theorems/148-no-cloning-quantum-teleportation/paper.pdf) |
| 149 | **Bell–CHSH Inequality (≤ 2) & Tsirelson's Quantum Bound (≤ 2√2)** (CHSH 1969, Tsirelson 1980) | [`Theorem.lean`](theorems/149-chsh-bell-tsirelson-bound/Theorem.lean) | [`proof.md`](theorems/149-chsh-bell-tsirelson-bound/proof.md) | [`audit.md`](theorems/149-chsh-bell-tsirelson-bound/audit.md) | [`paper.tex`](theorems/149-chsh-bell-tsirelson-bound/paper.tex) · [`paper.pdf`](theorems/149-chsh-bell-tsirelson-bound/paper.pdf) |
| 150 | **Bernstein–Vazirani Quantum Query Separation (1 vs. n Queries)** (Bernstein–Vazirani 1993/1997) | [`Theorem.lean`](theorems/150-bernstein-vazirani-separation/Theorem.lean) | [`proof.md`](theorems/150-bernstein-vazirani-separation/proof.md) | [`audit.md`](theorems/150-bernstein-vazirani-separation/audit.md) | [`paper.tex`](theorems/150-bernstein-vazirani-separation/paper.tex) · [`paper.pdf`](theorems/150-bernstein-vazirani-separation/paper.pdf) |
| 151 | **Löb's Theorem & Gödel's Second Incompleteness Theorem** (Gödel 1931, Hilbert–Bernays 1939, Löb 1955) | [`Theorem.lean`](theorems/151-lob-godel-second-incompleteness/Theorem.lean) | [`proof.md`](theorems/151-lob-godel-second-incompleteness/proof.md) | [`audit.md`](theorems/151-lob-godel-second-incompleteness/audit.md) | [`paper.tex`](theorems/151-lob-godel-second-incompleteness/paper.tex) · [`paper.pdf`](theorems/151-lob-godel-second-incompleteness/paper.pdf) |
| 152 | **Ackermann Function & Primitive Recursive Separation** (Ackermann 1928, Péter 1935) | [`Theorem.lean`](theorems/152-ackermann-primitive-recursive-separation/Theorem.lean) | [`proof.md`](theorems/152-ackermann-primitive-recursive-separation/proof.md) | [`audit.md`](theorems/152-ackermann-primitive-recursive-separation/audit.md) | [`paper.tex`](theorems/152-ackermann-primitive-recursive-separation/paper.tex) · [`paper.pdf`](theorems/152-ackermann-primitive-recursive-separation/paper.pdf) |
| 153 | **Propositional Compactness & König's Lemma Core** (König 1927, Gödel 1930, Malcev 1936) | [`Theorem.lean`](theorems/153-propositional-compactness-konig/Theorem.lean) | [`proof.md`](theorems/153-propositional-compactness-konig/proof.md) | [`audit.md`](theorems/153-propositional-compactness-konig/audit.md) | [`paper.tex`](theorems/153-propositional-compactness-konig/paper.tex) · [`paper.pdf`](theorems/153-propositional-compactness-konig/paper.pdf) |
| 154 | **Translational Lemma & Hierarchy Collapse** (Ruby–Fischer 1965, Book 1972) | [`Theorem.lean`](theorems/154-translational-lemma-hierarchy-collapse/Theorem.lean) | [`proof.md`](theorems/154-translational-lemma-hierarchy-collapse/proof.md) | [`audit.md`](theorems/154-translational-lemma-hierarchy-collapse/audit.md) | [`paper.tex`](theorems/154-translational-lemma-hierarchy-collapse/paper.tex) · [`paper.pdf`](theorems/154-translational-lemma-hierarchy-collapse/paper.pdf) |
| 155 | **Book's Tally Language Theorem** (Book 1974) | [`Theorem.lean`](theorems/155-books-tally-language-theorem/Theorem.lean) | [`proof.md`](theorems/155-books-tally-language-theorem/proof.md) | [`audit.md`](theorems/155-books-tally-language-theorem/audit.md) | [`paper.tex`](theorems/155-books-tally-language-theorem/paper.tex) · [`paper.pdf`](theorems/155-books-tally-language-theorem/paper.pdf) |
| 156 | **Karp's 3-SAT → Subset-Sum → Partition Reductions** (Karp 1972) | [`Theorem.lean`](theorems/156-karp-subset-sum-partition/Theorem.lean) | [`proof.md`](theorems/156-karp-subset-sum-partition/proof.md) | [`audit.md`](theorems/156-karp-subset-sum-partition/audit.md) | [`paper.tex`](theorems/156-karp-subset-sum-partition/paper.tex) · [`paper.pdf`](theorems/156-karp-subset-sum-partition/paper.pdf) |
| 157 | **Comparison Sorting Lower Bound & Adversary Bound** (Ford–Johnson 1959, Knuth 1973) | [`Theorem.lean`](theorems/157-comparison-sorting-lower-bound/Theorem.lean) | [`proof.md`](theorems/157-comparison-sorting-lower-bound/proof.md) | [`audit.md`](theorems/157-comparison-sorting-lower-bound/audit.md) | [`paper.tex`](theorems/157-comparison-sorting-lower-bound/paper.tex) · [`paper.pdf`](theorems/157-comparison-sorting-lower-bound/paper.pdf) |
| 158 | **Fine-Grained APSP ↔ Min-Plus Product ↔ Negative Triangle Equivalence** (Williams–Williams 2010/2018) | [`Theorem.lean`](theorems/158-apsp-negative-triangle-equivalence/Theorem.lean) | [`proof.md`](theorems/158-apsp-negative-triangle-equivalence/proof.md) | [`audit.md`](theorems/158-apsp-negative-triangle-equivalence/audit.md) | [`paper.tex`](theorems/158-apsp-negative-triangle-equivalence/paper.tex) · [`paper.pdf`](theorems/158-apsp-negative-triangle-equivalence/paper.pdf) |
| 159 | **Post's Functional Completeness Theorem & Maximal Clones** (Post 1921/1941) | [`Theorem.lean`](theorems/159-posts-functional-completeness/Theorem.lean) | [`proof.md`](theorems/159-posts-functional-completeness/proof.md) | [`audit.md`](theorems/159-posts-functional-completeness/audit.md) | [`paper.tex`](theorems/159-posts-functional-completeness/paper.tex) · [`paper.pdf`](theorems/159-posts-functional-completeness/paper.pdf) |
| 160 | **Minsky–Papert Perceptrons Theorem (Parity PTF Degree ≥ n)** (Minsky–Papert 1969) | [`Theorem.lean`](theorems/160-minsky-papert-perceptrons/Theorem.lean) | [`proof.md`](theorems/160-minsky-papert-perceptrons/proof.md) | [`audit.md`](theorems/160-minsky-papert-perceptrons/audit.md) | [`paper.tex`](theorems/160-minsky-papert-perceptrons/paper.tex) · [`paper.pdf`](theorems/160-minsky-papert-perceptrons/paper.pdf) |
| 161 | **Gate-Elimination Circuit Lower Bounds (Schnorr 2n − 2)** (Schnorr 1974, Paul 1977) | [`Theorem.lean`](theorems/161-gate-elimination-circuit-lower-bound/Theorem.lean) | [`proof.md`](theorems/161-gate-elimination-circuit-lower-bound/proof.md) | [`audit.md`](theorems/161-gate-elimination-circuit-lower-bound/audit.md) | [`paper.tex`](theorems/161-gate-elimination-circuit-lower-bound/paper.tex) · [`paper.pdf`](theorems/161-gate-elimination-circuit-lower-bound/paper.pdf) |
| 162 | **Ben-Or–Cleve Algebraic Formulas via 3×3 Iterated Matrix Products** (Ben-Or–Cleve 1992) | [`Theorem.lean`](theorems/162-ben-or-cleve-algebraic-formulas/Theorem.lean) | [`proof.md`](theorems/162-ben-or-cleve-algebraic-formulas/proof.md) | [`audit.md`](theorems/162-ben-or-cleve-algebraic-formulas/audit.md) | [`paper.tex`](theorems/162-ben-or-cleve-algebraic-formulas/paper.tex) · [`paper.pdf`](theorems/162-ben-or-cleve-algebraic-formulas/paper.pdf) |
| 163 | **Hamming Sphere-Packing & Gilbert–Varshamov Coding Bounds** (Hamming 1950, Gilbert 1952, Varshamov 1957) | [`Theorem.lean`](theorems/163-hamming-gilbert-varshamov-bounds/Theorem.lean) | [`proof.md`](theorems/163-hamming-gilbert-varshamov-bounds/proof.md) | [`audit.md`](theorems/163-hamming-gilbert-varshamov-bounds/audit.md) | [`paper.tex`](theorems/163-hamming-gilbert-varshamov-bounds/paper.tex) · [`paper.pdf`](theorems/163-hamming-gilbert-varshamov-bounds/paper.pdf) |
| 164 | **Plotkin Bound & Walsh–Hadamard Code Tightness** (Plotkin 1960) | [`Theorem.lean`](theorems/164-plotkin-bound-hadamard-codes/Theorem.lean) | [`proof.md`](theorems/164-plotkin-bound-hadamard-codes/proof.md) | [`audit.md`](theorems/164-plotkin-bound-hadamard-codes/audit.md) | [`paper.tex`](theorems/164-plotkin-bound-hadamard-codes/paper.tex) · [`paper.pdf`](theorems/164-plotkin-bound-hadamard-codes/paper.pdf) |
| 165 | **Johnson–Lindenstrauss Rademacher Moment Core & Concentration** (Johnson–Lindenstrauss 1984, Achlioptas 2003) | [`Theorem.lean`](theorems/165-johnson-lindenstrauss-moment-core/Theorem.lean) | [`proof.md`](theorems/165-johnson-lindenstrauss-moment-core/proof.md) | [`audit.md`](theorems/165-johnson-lindenstrauss-moment-core/audit.md) | [`paper.tex`](theorems/165-johnson-lindenstrauss-moment-core/paper.tex) · [`paper.pdf`](theorems/165-johnson-lindenstrauss-moment-core/paper.pdf) |
| 166 | **Blum–Micali PRG Length Extension via Hybrid Argument** (Blum–Micali 1984) | [`Theorem.lean`](theorems/166-blum-micali-prg-extension/Theorem.lean) | [`proof.md`](theorems/166-blum-micali-prg-extension/proof.md) | [`audit.md`](theorems/166-blum-micali-prg-extension/audit.md) | [`paper.tex`](theorems/166-blum-micali-prg-extension/paper.tex) · [`paper.pdf`](theorems/166-blum-micali-prg-extension/paper.pdf) |
| 167 | **k-Wise Independent Moment & Tail Bounds (Pairwise & 4-Wise)** (Bellare–Rompel 1994, Schmidt–Siegel–Srinivasan 1995) | [`Theorem.lean`](theorems/167-kwise-independent-tail-bounds/Theorem.lean) | [`proof.md`](theorems/167-kwise-independent-tail-bounds/proof.md) | [`audit.md`](theorems/167-kwise-independent-tail-bounds/audit.md) | [`paper.tex`](theorems/167-kwise-independent-tail-bounds/paper.tex) · [`paper.pdf`](theorems/167-kwise-independent-tail-bounds/paper.pdf) |
| 168 | **Schnorr Sigma Protocol (Completeness, Special Soundness & Perfect HVZK)** (Schnorr 1989/1991) | [`Theorem.lean`](theorems/168-schnorr-sigma-protocol-hvzk/Theorem.lean) | [`proof.md`](theorems/168-schnorr-sigma-protocol-hvzk/proof.md) | [`audit.md`](theorems/168-schnorr-sigma-protocol-hvzk/audit.md) | [`paper.tex`](theorems/168-schnorr-sigma-protocol-hvzk/paper.tex) · [`paper.pdf`](theorems/168-schnorr-sigma-protocol-hvzk/paper.pdf) |
| 169 | **Pointcheval–Stern / Bellare–Neven Forking & Heavy-Row Splitting Lemma** (Pointcheval–Stern 1996/2000, Bellare–Neven 2006) | [`Theorem.lean`](theorems/169-forking-heavy-row-splitting-lemma/Theorem.lean) | [`proof.md`](theorems/169-forking-heavy-row-splitting-lemma/proof.md) | [`audit.md`](theorems/169-forking-heavy-row-splitting-lemma/audit.md) | [`paper.tex`](theorems/169-forking-heavy-row-splitting-lemma/paper.tex) · [`paper.pdf`](theorems/169-forking-heavy-row-splitting-lemma/paper.pdf) |
| 170 | **Nullstellensatz Proof System (Soundness & Parity Degree Lower Bound)** (Beame–Impagliazzo–Krajíček–Pitassi–Pudlák 1994/1996) | [`Theorem.lean`](theorems/170-nullstellensatz-proof-system/Theorem.lean) | [`proof.md`](theorems/170-nullstellensatz-proof-system/proof.md) | [`audit.md`](theorems/170-nullstellensatz-proof-system/audit.md) | [`paper.tex`](theorems/170-nullstellensatz-proof-system/paper.tex) · [`paper.pdf`](theorems/170-nullstellensatz-proof-system/paper.pdf) |
| 171 | **Sum-of-Squares (Positivstellensatz) Soundness & Pseudo-Expectation Duality Barrier** (Shor 1987, Grigoriev 2001, Lasserre 2001, Parrilo 2000) | [`Theorem.lean`](theorems/171-sum-of-squares-pseudo-expectation/Theorem.lean) | [`proof.md`](theorems/171-sum-of-squares-pseudo-expectation/proof.md) | [`audit.md`](theorems/171-sum-of-squares-pseudo-expectation/audit.md) | [`paper.tex`](theorems/171-sum-of-squares-pseudo-expectation/paper.tex) · [`paper.pdf`](theorems/171-sum-of-squares-pseudo-expectation/paper.pdf) |
| 172 | **Ehrenfeucht–Fraïssé Games, Hanf Locality & Graph Connectivity ∉ FO** (Hanf 1965, Fagin 1975) | [`Theorem.lean`](theorems/172-hanf-locality-connectivity-not-fo/Theorem.lean) | [`proof.md`](theorems/172-hanf-locality-connectivity-not-fo/proof.md) | [`audit.md`](theorems/172-hanf-locality-connectivity-not-fo/audit.md) | [`paper.tex`](theorems/172-hanf-locality-connectivity-not-fo/paper.tex) · [`paper.pdf`](theorems/172-hanf-locality-connectivity-not-fo/paper.pdf) |
| 173 | **Superdense Coding & Bell-Basis Orthonormality** (Bennett–Wiesner 1992) | [`Theorem.lean`](theorems/173-superdense-coding-bell-basis/Theorem.lean) | [`proof.md`](theorems/173-superdense-coding-bell-basis/proof.md) | [`audit.md`](theorems/173-superdense-coding-bell-basis/audit.md) | [`paper.tex`](theorems/173-superdense-coding-bell-basis/paper.tex) · [`paper.pdf`](theorems/173-superdense-coding-bell-basis/paper.pdf) |
| 174 | **Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core** (Shor 1994/1997) | [`Theorem.lean`](theorems/174-shor-order-finding-factoring-core/Theorem.lean) | [`proof.md`](theorems/174-shor-order-finding-factoring-core/proof.md) | [`audit.md`](theorems/174-shor-order-finding-factoring-core/audit.md) | [`paper.tex`](theorems/174-shor-order-finding-factoring-core/paper.tex) · [`paper.pdf`](theorems/174-shor-order-finding-factoring-core/paper.pdf) |
| 175 | **Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n})** (Gottesman 1998, Aaronson–Gottesman 2004) | [`Theorem.lean`](theorems/175-gottesman-knill-clifford-simulation/Theorem.lean) | [`proof.md`](theorems/175-gottesman-knill-clifford-simulation/proof.md) | [`audit.md`](theorems/175-gottesman-knill-clifford-simulation/audit.md) | [`paper.tex`](theorems/175-gottesman-knill-clifford-simulation/paper.tex) · [`paper.pdf`](theorems/175-gottesman-knill-clifford-simulation/paper.pdf) |
| 176 | **Context-Free Languages: Closure Properties & Chomsky Normal Form** (Chomsky 1959) | [`Theorem.lean`](theorems/176-cfl-closure-chomsky-normal-form/Theorem.lean) | [`proof.md`](theorems/176-cfl-closure-chomsky-normal-form/proof.md) | [`audit.md`](theorems/176-cfl-closure-chomsky-normal-form/audit.md) | [`paper.tex`](theorems/176-cfl-closure-chomsky-normal-form/paper.tex) · [`paper.pdf`](theorems/176-cfl-closure-chomsky-normal-form/paper.pdf) |
| 177 | **Pushdown Automata (PDA) ↔ Context-Free Grammar Equivalence Core** (Chomsky 1962, Evey 1963) | [`Theorem.lean`](theorems/177-pda-cfg-equivalence-core/Theorem.lean) | [`proof.md`](theorems/177-pda-cfg-equivalence-core/proof.md) | [`audit.md`](theorems/177-pda-cfg-equivalence-core/audit.md) | [`paper.tex`](theorems/177-pda-cfg-equivalence-core/paper.tex) · [`paper.pdf`](theorems/177-pda-cfg-equivalence-core/paper.pdf) |
| 178 | **Horn-SAT Unit-Propagation Completeness & Minimal Model Characterization** (Dowling–Gallier 1984) | [`Theorem.lean`](theorems/178-horn-sat-unit-propagation/Theorem.lean) | [`proof.md`](theorems/178-horn-sat-unit-propagation/proof.md) | [`audit.md`](theorems/178-horn-sat-unit-propagation/audit.md) | [`paper.tex`](theorems/178-horn-sat-unit-propagation/paper.tex) · [`paper.pdf`](theorems/178-horn-sat-unit-propagation/paper.pdf) |
| 179 | **Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum)** (Gajentaan–Overmars 1995, Pătraşcu 2010) | [`Theorem.lean`](theorems/179-fine-grained-3sum-reductions/Theorem.lean) | [`proof.md`](theorems/179-fine-grained-3sum-reductions/proof.md) | [`audit.md`](theorems/179-fine-grained-3sum-reductions/audit.md) | [`paper.tex`](theorems/179-fine-grained-3sum-reductions/paper.tex) · [`paper.pdf`](theorems/179-fine-grained-3sum-reductions/paper.pdf) |
| 180 | **Karp's Set Cover, Hitting Set Duality & Exact Cover Reductions** (Karp 1972) | [`Theorem.lean`](theorems/180-karp-set-cover-hitting-set-x3c/Theorem.lean) | [`proof.md`](theorems/180-karp-set-cover-hitting-set-x3c/proof.md) | [`audit.md`](theorems/180-karp-set-cover-hitting-set-x3c/audit.md) | [`paper.tex`](theorems/180-karp-set-cover-hitting-set-x3c/paper.tex) · [`paper.pdf`](theorems/180-karp-set-cover-hitting-set-x3c/paper.pdf) |
| 181 | **Linear Programming Weak Duality & Complementary Slackness** (von Neumann 1947, Gale–Kuhn–Tucker 1951) | [`Theorem.lean`](theorems/181-lp-weak-duality-complementary-slackness/Theorem.lean) | [`proof.md`](theorems/181-lp-weak-duality-complementary-slackness/proof.md) | [`audit.md`](theorems/181-lp-weak-duality-complementary-slackness/audit.md) | [`paper.tex`](theorems/181-lp-weak-duality-complementary-slackness/paper.tex) · [`paper.pdf`](theorems/181-lp-weak-duality-complementary-slackness/paper.pdf) |
| 182 | **Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core)** (Ford–Fulkerson 1956) | [`Theorem.lean`](theorems/182-max-flow-min-cut-ford-fulkerson/Theorem.lean) | [`proof.md`](theorems/182-max-flow-min-cut-ford-fulkerson/proof.md) | [`audit.md`](theorems/182-max-flow-min-cut-ford-fulkerson/audit.md) | [`paper.tex`](theorems/182-max-flow-min-cut-ford-fulkerson/paper.tex) · [`paper.pdf`](theorems/182-max-flow-min-cut-ford-fulkerson/paper.pdf) |
| 183 | **Hall's Marriage Theorem & König's Bipartite Matching–Vertex Cover Duality** (Hall 1935, König 1931) | [`Theorem.lean`](theorems/183-hall-marriage-konig-bipartite/Theorem.lean) | [`proof.md`](theorems/183-hall-marriage-konig-bipartite/proof.md) | [`audit.md`](theorems/183-hall-marriage-konig-bipartite/audit.md) | [`paper.tex`](theorems/183-hall-marriage-konig-bipartite/paper.tex) · [`paper.pdf`](theorems/183-hall-marriage-konig-bipartite/paper.pdf) |
| 184 | **Monotone Karchmer–Wigderson Games (Monotone Formula Depth = Monotone KW Communication)** (Karchmer–Wigderson 1988) | [`Theorem.lean`](theorems/184-monotone-karchmer-wigderson-games/Theorem.lean) | [`proof.md`](theorems/184-monotone-karchmer-wigderson-games/proof.md) | [`audit.md`](theorems/184-monotone-karchmer-wigderson-games/audit.md) | [`paper.tex`](theorems/184-monotone-karchmer-wigderson-games/paper.tex) · [`paper.pdf`](theorems/184-monotone-karchmer-wigderson-games/paper.pdf) |
| 185 | **Constant-Depth Threshold Circuits (TC⁰): Symmetric Functions & PARITY via Majority Gates** (Chandra–Stockmeyer–Vishkin 1984) | [`Theorem.lean`](theorems/185-tc0-threshold-circuits-symmetric-parity/Theorem.lean) | [`proof.md`](theorems/185-tc0-threshold-circuits-symmetric-parity/proof.md) | [`audit.md`](theorems/185-tc0-threshold-circuits-symmetric-parity/audit.md) | [`paper.tex`](theorems/185-tc0-threshold-circuits-symmetric-parity/paper.tex) · [`paper.pdf`](theorems/185-tc0-threshold-circuits-symmetric-parity/paper.pdf) |
| 186 | **Alon's Combinatorial Nullstellensatz (Non-Vanishing Theorem on Finite Grids)** (Alon 1999) | [`Theorem.lean`](theorems/186-alon-combinatorial-nullstellensatz/Theorem.lean) | [`proof.md`](theorems/186-alon-combinatorial-nullstellensatz/proof.md) | [`audit.md`](theorems/186-alon-combinatorial-nullstellensatz/audit.md) | [`paper.tex`](theorems/186-alon-combinatorial-nullstellensatz/paper.tex) · [`paper.pdf`](theorems/186-alon-combinatorial-nullstellensatz/paper.pdf) |
| 187 | **Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation** (Valiant 1979) | [`Theorem.lean`](theorems/187-algebraic-branching-programs-valiant/Theorem.lean) | [`proof.md`](theorems/187-algebraic-branching-programs-valiant/proof.md) | [`audit.md`](theorems/187-algebraic-branching-programs-valiant/audit.md) | [`paper.tex`](theorems/187-algebraic-branching-programs-valiant/paper.tex) · [`paper.pdf`](theorems/187-algebraic-branching-programs-valiant/paper.pdf) |
| 188 | **Hoeffding-Style Integer MGF Concentration for Bounded Independent Sums** (Hoeffding 1963) | [`Theorem.lean`](theorems/188-hoeffding-integer-mgf-concentration/Theorem.lean) | [`proof.md`](theorems/188-hoeffding-integer-mgf-concentration/proof.md) | [`audit.md`](theorems/188-hoeffding-integer-mgf-concentration/audit.md) | [`paper.tex`](theorems/188-hoeffding-integer-mgf-concentration/paper.tex) · [`paper.pdf`](theorems/188-hoeffding-integer-mgf-concentration/paper.pdf) |
| 189 | **Mantel's & Turán's Extremal Graph Theorems** (Mantel 1907, Turán 1941) | [`Theorem.lean`](theorems/189-mantel-turan-extremal-graph-theorems/Theorem.lean) | [`proof.md`](theorems/189-mantel-turan-extremal-graph-theorems/proof.md) | [`audit.md`](theorems/189-mantel-turan-extremal-graph-theorems/audit.md) | [`paper.tex`](theorems/189-mantel-turan-extremal-graph-theorems/paper.tex) · [`paper.pdf`](theorems/189-mantel-turan-extremal-graph-theorems/paper.pdf) |
| 190 | **Ramsey's Theorem & the Erdős–Szekeres Binomial Upper Bound** (Ramsey 1930, Erdős–Szekeres 1935) | [`Theorem.lean`](theorems/190-ramsey-erdos-szekeres-bound/Theorem.lean) | [`proof.md`](theorems/190-ramsey-erdos-szekeres-bound/proof.md) | [`audit.md`](theorems/190-ramsey-erdos-szekeres-bound/audit.md) | [`paper.tex`](theorems/190-ramsey-erdos-szekeres-bound/paper.tex) · [`paper.pdf`](theorems/190-ramsey-erdos-szekeres-bound/paper.pdf) |
| 191 | **Carter–Wegman 2-Universal Hashing & Expected Collision Bound** (Carter–Wegman 1979) | [`Theorem.lean`](theorems/191-carter-wegman-2universal-hashing/Theorem.lean) | [`proof.md`](theorems/191-carter-wegman-2universal-hashing/proof.md) | [`audit.md`](theorems/191-carter-wegman-2universal-hashing/audit.md) | [`paper.tex`](theorems/191-carter-wegman-2universal-hashing/paper.tex) · [`paper.pdf`](theorems/191-carter-wegman-2universal-hashing/paper.pdf) |
| 192 | **Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding)** (Pedersen 1991) | [`Theorem.lean`](theorems/192-pedersen-commitment-hiding-binding/Theorem.lean) | [`proof.md`](theorems/192-pedersen-commitment-hiding-binding/proof.md) | [`audit.md`](theorems/192-pedersen-commitment-hiding-binding/audit.md) | [`paper.tex`](theorems/192-pedersen-commitment-hiding-binding/paper.tex) · [`paper.pdf`](theorems/192-pedersen-commitment-hiding-binding/paper.pdf) |
| 193 | **Cramer–Damgård–Schoenmakers (CDS) OR-Composition of Sigma Protocols** (CDS 1994) | [`Theorem.lean`](theorems/193-cds-sigma-or-composition/Theorem.lean) | [`proof.md`](theorems/193-cds-sigma-or-composition/proof.md) | [`audit.md`](theorems/193-cds-sigma-or-composition/audit.md) | [`paper.tex`](theorems/193-cds-sigma-or-composition/paper.tex) · [`paper.pdf`](theorems/193-cds-sigma-or-composition/paper.pdf) |
| 194 | **1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core** (Even–Goldreich–Lempel 1985, Yao 1986) | [`Theorem.lean`](theorems/194-oblivious-transfer-yao-garbled-gate/Theorem.lean) | [`proof.md`](theorems/194-oblivious-transfer-yao-garbled-gate/proof.md) | [`audit.md`](theorems/194-oblivious-transfer-yao-garbled-gate/audit.md) | [`paper.tex`](theorems/194-oblivious-transfer-yao-garbled-gate/paper.tex) · [`paper.pdf`](theorems/194-oblivious-transfer-yao-garbled-gate/paper.pdf) |
| 195 | **Büchi–Elgot–Trakhtenbrot Core (DFA Acceptance Defined in Existential MSO Logic)** (Büchi 1960, Elgot 1961, Trakhtenbrot 1961) | [`Theorem.lean`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/Theorem.lean) | [`proof.md`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/proof.md) | [`audit.md`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/audit.md) | [`paper.tex`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/paper.tex) · [`paper.pdf`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/paper.pdf) |
| 196 | **Randomized Query Complexity Lower Bound for PARITY (Yao's Minimax Core)** (Yao 1977) | [`Theorem.lean`](theorems/196-randomized-query-parity-lower-bound/Theorem.lean) | [`proof.md`](theorems/196-randomized-query-parity-lower-bound/proof.md) | [`audit.md`](theorems/196-randomized-query-parity-lower-bound/audit.md) | [`paper.tex`](theorems/196-randomized-query-parity-lower-bound/paper.tex) · [`paper.pdf`](theorems/196-randomized-query-parity-lower-bound/paper.pdf) |
| 197 | **DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution** (DPLL 1962) | [`Theorem.lean`](theorems/197-dpll-soundness-completeness-resolution/Theorem.lean) | [`proof.md`](theorems/197-dpll-soundness-completeness-resolution/proof.md) | [`audit.md`](theorems/197-dpll-soundness-completeness-resolution/audit.md) | [`paper.tex`](theorems/197-dpll-soundness-completeness-resolution/paper.tex) · [`paper.pdf`](theorems/197-dpll-soundness-completeness-resolution/paper.pdf) |
| 198 | **Clifford+T Gate Algebra over ℤ[√2, i] & Non-Cliffordness of the T Gate** (Boykin et al. 1999) | [`Theorem.lean`](theorems/198-clifford-t-gate-algebra-non-clifford/Theorem.lean) | [`proof.md`](theorems/198-clifford-t-gate-algebra-non-clifford/proof.md) | [`audit.md`](theorems/198-clifford-t-gate-algebra-non-clifford/audit.md) | [`paper.tex`](theorems/198-clifford-t-gate-algebra-non-clifford/paper.tex) · [`paper.pdf`](theorems/198-clifford-t-gate-algebra-non-clifford/paper.pdf) |
| 199 | **Quantum Error Correction: 3-Qubit Bit/Phase-Flip Codes & 9-Qubit Shor Code Core** (Shor 1995) | [`Theorem.lean`](theorems/199-quantum-error-correction-shor-code/Theorem.lean) | [`proof.md`](theorems/199-quantum-error-correction-shor-code/proof.md) | [`audit.md`](theorems/199-quantum-error-correction-shor-code/audit.md) | [`paper.tex`](theorems/199-quantum-error-correction-shor-code/paper.tex) · [`paper.pdf`](theorems/199-quantum-error-correction-shor-code/paper.pdf) |
| 200 | **Quantum Phase Estimation (QPE) Exact Dyadic Eigenphase Recovery** (Kitaev 1995, CEMM 1998) | [`Theorem.lean`](theorems/200-quantum-phase-estimation-dyadic/Theorem.lean) | [`proof.md`](theorems/200-quantum-phase-estimation-dyadic/proof.md) | [`audit.md`](theorems/200-quantum-phase-estimation-dyadic/audit.md) | [`paper.tex`](theorems/200-quantum-phase-estimation-dyadic/paper.tex) · [`paper.pdf`](theorems/200-quantum-phase-estimation-dyadic/paper.pdf) |

---

## Comprehensive Theorem Summaries

### 01. Undecidability of the Halting Problem & Post's Theorem
- **Directory:** [`theorems/01-undecidability-of-halting/`](theorems/01-undecidability-of-halting/)
- **Historical Context:** In 1936, Alan Turing resolved Hilbert and Ackermann's *Entscheidungsproblem* negatively by introducing the Turing machine, encoding programs as strings, and transplanting Georg Cantor's (1891) diagonal argument into computation. In 1944, Emil Post characterized decidable (recursive) sets as those that are simultaneously Turing-recognizable and co-Turing-recognizable, establishing $\overline{\mathrm{HALT}}$ as the canonical non-recognizable language.
- **Formalized Statements:**
  - `cantor_no_surjection`: No function $f : \alpha \to (\alpha \to \mathrm{Bool})$ is surjective.
  - `halting_undecidable`: In any computability model with injective pairing $\lfloor \alpha, x \rfloor$, universal evaluation, and an effective diagonalizer, $\mathrm{HALT} = \{\lfloor \alpha, x \rfloor : M_\alpha(x) \text{ halts}\}$ is undecidable.
  - `decidable_iff_recognizable_and_co_recognizable`: *L* is decidable if and only if both *L* and $\overline{L}$ are Turing-recognizable.
  - `halt_compl_not_recognizable`: Assuming HALT is Turing-recognizable, $\overline{\mathrm{HALT}}$ is not Turing-recognizable.
- **Proof Architecture & Axioms:** Constructs the anti-diagonal machine $D = M_\beta$ that runs a hypothetical decider *H* on $\lfloor \alpha, \alpha \rfloor$ and flips its halting behavior; evaluating $M_\beta(\beta)$ yields an immediate contradiction. Notably, `halting_undecidable` is completely constructive and depends on **zero Lean axioms**; Post's theorem uses only `[propext, Classical.choice, Quot.sound]`.

### 02. Implication Graph Characterization of 2-SAT
- **Directory:** [`theorems/02-2sat-implication-graph/`](theorems/02-2sat-implication-graph/)
- **Historical Context:** Whereas 3-SAT is **NP**-complete (Cook 1971, Levin 1973), 2-SAT is solvable in linear time and is **NL**-complete. Following Krom (1967) and Even–Itai–Shamir (1976), Aspvall, Plass, and Tarjan (1979) gave the canonical implication-graph characterization: a 2-CNF formula $\varphi$ is satisfiable iff no variable $x_i$ and its negation $\neg x_i$ are mutually reachable in $G_\varphi$.
- **Formalized Statements:**
  - `reach_contrapositive`: $u \leadsto v \implies \neg v \leadsto \neg u$ in $G_\varphi$.
  - `cycle_implies_unsat`: If $\exists i,\; x_i \leadsto \neg x_i \land \neg x_i \leadsto x_i$, then $\varphi$ is unsatisfiable.
  - `no_cycle_implies_sat`: If no variable lies in a contradictory cycle, then $\varphi$ is satisfiable.
  - `two_sat_iff_no_contradictory_cycle`: Full bidirectional equivalence over `Fin n`.
- **Proof Architecture & Axioms:** For the converse, formalizes the iterative greedy partial-assignment closure (`extendPartial`), proving that picking an unassigned variable *x* and a literal $\ell \in \{x, \neg x\}$ with $\neg(\ell \leadsto \neg \ell)$ and closing under reachability preserves consistency (`Closed φ P`) via two applications of contrapositive symmetry, terminating by strong induction on the unassigned variable count `countNone P`. Axioms: `[propext, Classical.choice, Quot.sound]` (`reach_contrapositive` uses zero axioms).

### 03. Vertex Cover–Independent Set Duality & Karp's Reductions from SAT
- **Directory:** [`theorems/03-sat-indset-vertexcover-reductions/`](theorems/03-sat-indset-vertexcover-reductions/)
- **Historical Context:** One year after Cook's 1971 theorem, Richard Karp (1972) showed that 21 foundational combinatorial problems are **NP**-complete via polynomial-time many-one reductions, establishing gadget-based reductions from SAT to Independent Set (INDSET) and Vertex Cover (VERTEXCOVER).
- **Formalized Statements:**
  - `isVertexCover_iff_compl_isIndependentSet`: $S \subseteq V$ is a vertex cover of *G* iff $V \setminus S$ is an independent set.
  - `vertexCover_le_iff_independentSet_ge`: For $k \le N$, *G* has a vertex cover of size $\le k$ iff *G* has an independent set of size $\ge N - k$.
  - `sat_iff_indset`: A CNF formula $\varphi$ with *m* clauses is satisfiable iff its conflict graph $G_\varphi$ (clause cliques + complementary-literal conflict edges) has an independent set of size $\ge m$.
  - `sat_iff_vertexCover`: For $m \le N$, $\varphi$ is satisfiable iff $G_\varphi$ has a vertex cover of size $\le N - m$.
- **Proof Architecture & Axioms:** Builds finite subset cardinality (`card`), complement summation (`card S + card (compl S) = N`), and fiber double-counting (`card_eq_sum_fibers`) from first principles to prove that any independent set of size $\ge m$ picks exactly one literal occurrence per clause, inducing a consistent satisfying assignment. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 04. Savitch's Midpoint Reachability Recursion & $\mathbf{PSPACE} = \mathbf{NPSPACE}$
- **Directory:** [`theorems/04-savitch-midpoint-reachability/`](theorems/04-savitch-midpoint-reachability/)
- **Historical Context:** In 1970, Walter J. Savitch proved $\mathbf{NSPACE}(s(n)) \subseteq \mathbf{DSPACE}(s(n)^2)$ for all $s(n) \ge \log n$, yielding the landmark collapse $\mathbf{PSPACE} = \mathbf{NPSPACE}$. Because memory can be erased and reused across recursive calls (unlike time), divide-and-conquer midpoint reachability reduces stack depth to $\lceil \log_2 n \rceil$ at the cost of superpolynomial time.
- **Formalized Statements:**
  - `reachPow_zero_iff`: $\mathrm{Reach}(u, v, 0) \iff u = v \lor (u, v) \in E$.
  - `reachPow_succ_iff`: $\mathrm{Reach}(u, v, i + 1) \iff \exists w,\; \mathrm{Reach}(u, w, i) \land \mathrm{Reach}(w, v, i)$.
  - `reachable_iff_reachWithin_pred` & `reachable_iff_reachPow`: In any *n*-vertex digraph, reachability is equivalent to reachability within $n - 1$ steps, and hence to $\mathrm{Reach}(s, t, i)$ whenever $n \le 2^i$.
  - `savitchRec_iff_reachPow`: Full correctness of the executable recursive Boolean procedure `savitchRec adj u v i`.
  - `pspace_eq_npspace`: $\mathbf{PSPACE} = \mathbf{NPSPACE}$ derived from Savitch's inclusion and $\log_2 n \le n^c$.
- **Proof Architecture & Axioms:** Proves the finite pigeonhole principle (`pigeonhole`) and explicit loop-excision walk shortening (`shorten_walk`) from scratch over `Fin n`. Axioms: `[propext, Classical.choice, Quot.sound]` (`pspace_eq_npspace` uses only `[propext, Quot.sound]`).

### 05. The Schwartz–Zippel Lemma
- **Directory:** [`theorems/05-schwartz-zippel-lemma/`](theorems/05-schwartz-zippel-lemma/)
- **Historical Context:** Independently discovered by DeMillo and Lipton (1978), Zippel (1979), and Schwartz (1980), the Schwartz–Zippel Lemma is the foundation of randomized Polynomial Identity Testing ($\mathrm{PIT} \in \mathbf{coRP}$), algebraic interactive proofs ($\mathbf{IP} = \mathbf{PSPACE}$), and derandomization-to-lower-bound connections (Kabanets–Impagliazzo 2004).
- **Formalized Statements:**
  - `univariate_root_bound`: Any nonzero univariate integer polynomial of degree $\le d$ has at most *d* roots in any duplicate-free finite list $S \subseteq \mathbb{Z}$.
  - `schwartz_zippel`: For $n \ge 1$, any nonzero *n*-variable integer polynomial *P* of total degree $\le d$ vanishes on at most $d \cdot |S|^{n - 1}$ points of the grid $S^n$ (equivalently $\Pr_{r \sim S^n}[P(r) = 0] \le d / |S|$).
- **Proof Architecture & Axioms:** Implements constructive Ruffini synthetic division (`ruffini`) over `Int` to factor $(x - r)$ out of univariate polynomials and prove the base case via the integral domain property `Int.mul_eq_zero`. Models *n*-variable polynomials recursively (`MPoly 0 = Int`, `MPoly (n + 1) = List (MPoly n)`), extracts the highest nonzero $x_0$-coefficient $P_t$ (`leading_term`), and splits the grid sum over $P_t(r') = 0$ vs. $P_t(r') \neq 0$ by induction on *n*. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 06. Deterministic Communication Complexity: Rectangles, Fooling Sets & $D(\mathrm{EQ}_n) \ge n$
- **Directory:** [`theorems/06-communication-complexity-fooling-sets/`](theorems/06-communication-complexity-fooling-sets/)
- **Historical Context:** Founded by Andrew Yao (1979), two-party communication complexity isolates the information-transfer bottleneck between Alice (holding *x*) and Bob (holding *y*), powering lower bounds for VLSI circuits, streaming algorithms, data structures, single-tape Turing machines, and circuit depth (Karchmer–Wigderson 1988).
- **Formalized Statements:**
  - `Protocol.leaves_le_two_pow_depth`: Every protocol tree satisfies $\mathrm{leaves}(P) \le 2^{\mathrm{depth}(P)}$.
  - `Protocol.transcript_rectangle` & `Protocol.transcript_monochromatic`: Every transcript induces a monochromatic combinatorial rectangle $A \times B \subseteq X \times Y$.
  - `fooling_set_leaves_bound` & `fooling_set_depth_bound`: Any *b*-fooling set *S* for *f* forces $|S| \le \mathrm{leaves}(P) \le 2^{\mathrm{depth}(P)}$ for every deterministic protocol *P* computing *f*.
  - `eq_comm_lower_bound`: Every deterministic protocol computing $\mathrm{EQ}_n$ on *n*-bit inputs has depth $\ge n$.
- **Proof Architecture & Axioms:** Models deterministic protocols as inductive binary trees (`Protocol X Y`), proves rectangle closure by structural induction on transcripts, establishes injectivity of transcripts on fooling sets, and applies the bound to the diagonal fooling set of size $2^n$ for $\mathrm{EQ}_n$. Axioms: `[propext, Classical.choice, Quot.sound]` (`transcript_rectangle` uses only `[propext]`).

### 07. The Deterministic Time Hierarchy Theorem & $\mathbf{P} \subsetneq \mathbf{EXP}$
- **Directory:** [`theorems/07-time-hierarchy-theorem/`](theorems/07-time-hierarchy-theorem/)
- **Historical Context:** Hartmanis and Stearns (1965) established the first Time Hierarchy Theorem by replacing the halting oracle in Turing's diagonalization with a clocked universal simulator; Hennie and Stearns (1966) tightened the universal simulation overhead to $O(T \log T)$, yielding $f(n)\log f(n) = o(g(n)) \implies \mathbf{DTIME}(f) \subsetneq \mathbf{DTIME}(g)$ and the unconditional separation $\mathbf{P} \subsetneq \mathbf{EXP}$.
- **Formalized Statements:**
  - `pow_le_two_pow`, `poly_log_littleO`, `exp_log_littleO`: First-principles proofs over `Nat` that $n^c \le 2^n$ eventually, $n^a(\log_2 n^a + 1) = o(n^b)$ ($a < b$), and $2^n(\log_2 2^n + 1) = o(2^{2n})$.
  - `time_hierarchy`: If *g* is time-constructible and $f(n)(\log_2 f(n) + 1) = o(g(n))$, then $\mathbf{DTIME}(f) \subsetneq \mathbf{DTIME}(g)$.
  - `dtime_poly_hierarchy` & `p_strict_subset_exp`: $\mathbf{DTIME}(n^a) \subsetneq \mathbf{DTIME}(n^b)$ ($a < b$) and $\mathbf{P} \subsetneq \mathbf{EXP}$.
- **Proof Architecture & Axioms:** Combines elementary `Nat.log2` and `two_pow_ge_sq` ($m^2 \le 2^m$ for $m \ge 4$) growth bounds with padded machine descriptions (`padDesc`) and clocked diagonalization. Entirely constructive: depends only on `[propext, Quot.sound]` (zero `Classical.choice`).

### 08. The Space Hierarchy Theorem & $\mathbf{L} \subsetneq \mathbf{PSPACE}$
- **Directory:** [`theorems/08-space-hierarchy-theorem/`](theorems/08-space-hierarchy-theorem/)
- **Historical Context:** Stearns, Hartmanis, and Lewis (1965) proved that deterministic space exhibits an even sharper hierarchy than time: because a fixed universal machine simulates any *k*-tape machine with only a constant-factor space overhead (using an $O(g(n))$-bit step counter to detect loops), $f(n) = o(g(n))$ alone suffices to separate $\mathbf{DSPACE}(f)$ from $\mathbf{DSPACE}(g)$.
- **Formalized Statements:**
  - `log2_succ_littleO_id` & `pow_littleO_pow`: $\log_2 n + 1 = o(n)$ and $n^a = o(n^b)$ ($a < b$).
  - `space_hierarchy`: If *g* is space-constructible and $f(n) = o(g(n))$, then $\mathbf{DSPACE}(f) \subsetneq \mathbf{DSPACE}(g)$.
  - `dspace_poly_hierarchy` & `l_strict_subset_pspace`: $\mathbf{DSPACE}(n^a) \subsetneq \mathbf{DSPACE}(n^b)$ ($a < b$) and $\mathbf{L} \subsetneq \mathbf{PSPACE}$.
- **Proof Architecture & Axioms:** Formalizes constant-factor space simulation diagonalization with padded descriptions and proves $\mathbf{L} \subsetneq \mathbf{DSPACE}(n) \subseteq \mathbf{PSPACE}$. Entirely constructive: depends only on `[propext, Quot.sound]`.

### 09. Ladner's Theorem (Existence of **NP**-Intermediate Languages)
- **Directory:** [`theorems/09-ladners-theorem/`](theorems/09-ladners-theorem/)
- **Historical Context:** In 1975, Richard E. Ladner proved that if $\mathbf{P} \neq \mathbf{NP}$, then **NP** does not split into just **P** and **NPC**: there exist **NP**-intermediate languages neither in **P** nor **NP**-complete. His proof introduced *delayed diagonalization*, adaptively alternating between defeating polynomial-time deciders and polynomial-time reductions from SAT.
- **Formalized Statements:**
  - `step_fn_unbounded_or_eventually_const` & `step_fn_crosses`: Every step function $f : \mathbb{N} \to \mathbb{N}$ ($f(0) = 0$, $f(n+1) \in \{f(n), f(n)+1\}$) either tends to $\infty$ (crossing every integer $j \mapsto j+1$) or is eventually constant.
  - `no_even_sticking_point` & `no_odd_sticking_point`: Under $\mathbf{P} \neq \mathbf{NP}$, the progress function *f* cannot stick at any $2i$ (forcing $L_f \in \mathbf{P}$ and $L_f =^{\text{ae}} \mathrm{SAT}$) or any $2i+1$ (forcing $\mathrm{SAT} \le_p L_f$ with $L_f$ finite).
  - `f_tends_to_infty`, `ladners_theorem`, & `np_ne_p_union_npc`: Under $\mathbf{P} \neq \mathbf{NP}$, $L_f = \{x : x \in \mathrm{SAT} \land f(|x|) \text{ is even}\} \in \mathbf{NP} \setminus (\mathbf{P} \cup \mathbf{NPC})$.
- **Proof Architecture & Axioms:** Proves the discrete dichotomy and intermediate-value lemmas from first principles over `Nat`, then derives both sticking-point contradictions cleanly from the exhaustiveness-in-the-limit specification. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 10. The Immerman–Szelepcsényi Theorem (Inductive Counting & $\mathbf{NL} = \mathbf{coNL}$)
- **Directory:** [`theorems/10-immerman-szelepcsenyi-nl-conl/`](theorems/10-immerman-szelepcsenyi-nl-conl/)
- **Historical Context:** Independently discovered by Neil Immerman and Róbert Szelepcsényi (1987/1988, 1995 Gödel Prize), this theorem resolved the decades-old LBA complementation problem by proving $\mathbf{NSPACE}(s(n)) = \mathbf{coNSPACE}(s(n))$ for $s(n) \ge \log n$, and in particular $\mathbf{NL} = \mathbf{coNL}$, via the *inductive counting* technique.
- **Formalized Statements:**
  - `reachCount_zero`: $c_0 = |R_0(s)| = 1$.
  - `nodup_subset_eq_length_implies_mem`: Any duplicate-free list $L_1 \subseteq L_2$ with $|L_1| = |L_2|$ contains every element of $L_2$.
  - `not_reachWithin_succ_iff_cert`: $v \notin R_{k+1}(s)$ iff there exists a duplicate-free list *L* of $c_k$ vertices in $R_k(s)$ none of which equals *v* or has an edge to *v*.
  - `reachCount_succ_iff_cert`: Exact unique certification of $c_{k+1}$ from $c_k$ via a cover $(Y, N)$ of $\mathrm{Fin}\,n$.
  - `not_reachable_iff_cert` & `nl_eq_conl`: Exact non-reachability certification for $\overline{\mathrm{STCON}}$ and the resulting closure $\mathbf{NL} = \mathbf{coNL}$.
- **Proof Architecture & Axioms:** Proves the exhaustive-witness pigeonhole lemma and both directions of the inductive counting certificates directly on finite digraphs over `Fin n`, then deduces $\mathbf{NL} = \mathbf{coNL}$ from **NL**-completeness of STCON. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 11. Shannon's Counting Lower Bound & Circuit Prefix Embedding
- **Directory:** [`theorems/11-shannon-counting-circuit-hierarchy/`](theorems/11-shannon-counting-circuit-hierarchy/)
- **Historical Context:** In 1949, Claude Shannon proved the first exponential circuit lower bound: almost every Boolean function on *n* variables requires circuit size $\Omega(2^n / n)$, establishing the stark contrast between counting-based existence proofs and explicit **NP** lower bounds.
- **Formalized Statements:**
  - `prefix_circuit_size_iff`: For $k \le n$, $g(x_1,\dots,x_n) = f(x_1,\dots,x_k)$ has a fan-in-2 Boolean circuit of size $\le s$ iff *f* has a circuit of size $\le s$.
  - `shannon_arithmetic` & `shannon_counting`: For every $n \ge 4$, the total number of fan-in-2 Boolean circuits of size $\le \lfloor 2^n / (8n) \rfloor$ is strictly less than $2^{2^n}$, so some Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$ has no circuit of size $\le \lfloor 2^n / (8n) \rfloor$.
- **Proof Architecture & Axioms:** Formalizes acyclic fan-in-2 circuit DAGs (`Circuit n s`), lifting/restriction maps, complete enumerations of circuits (`allCircuits`) and truth tables (`allBoolLists`), and pure integer-power counting bounds. Axioms: `[propext, Classical.choice, Quot.sound]` (`prefix_circuit_size_iff` uses only `[propext, Quot.sound]`).

### 12. Weak Karp–Lipton Theorem (Decision-to-Search Self-Reduction for SAT)
- **Directory:** [`theorems/12-weak-karp-lipton/`](theorems/12-weak-karp-lipton/)
- **Historical Context:** In 1980, Richard Karp and Richard Lipton proved that $\mathbf{NP} \subseteq \mathbf{P/poly}$ collapses **PH** to $\mathbf{\Sigma_2^p}$. The crucial first step is turning a non-uniform decision circuit family $\{C_n\}$ for SAT into a polynomial-size search circuit family $\{D_n\}$ via downward self-reducibility.
- **Formalized Statements:**
  - `Formula.eval_subst`: $(\varphi[x_i := b])(\alpha) = \varphi(\mathrm{update}\,\alpha\,i\,b)$.
  - `weak_karp_lipton_correct`: Given any sound and complete decision oracle `decideSAT`, the *n*-query greedy self-reduction `findAssignment decideSAT φ` outputs a satisfying assignment for every satisfiable formula $\varphi$.
  - `weak_karp_lipton_lex_min`: `findAssignment decideSAT φ` outputs the **lexicographically smallest** satisfying assignment of $\varphi$.
- **Proof Architecture & Axioms:** Proves the loop invariant (`selfReduceAux_inv`) across stages $k = 0, \dots, n$ constructively. Entirely free of `Classical.choice`: depends only on `[propext, Quot.sound]`.

### 13. Karchmer–Wigderson Games (Formula Depth Equals Communication Complexity)
- **Directory:** [`theorems/13-karchmer-wigderson-games/`](theorems/13-karchmer-wigderson-games/)
- **Historical Context:** In 1988, Mauricio Karchmer and Avi Wigderson proved that the minimum depth of a fan-in-2 De Morgan formula computing any non-constant Boolean function *f* is *identically equal* to the deterministic communication complexity of the search relation $\mathrm{KW}_f$ (given $x \in f^{-1}(1)$ and $y \in f^{-1}(0)$, find *i* with $x_i \neq y_i$).
- **Formalized Statements:**
  - `formula_to_kwProtocol`: Every De Morgan formula *F* computing *f* yields a KW protocol *P* solving $\mathrm{KW}_f$ with $P.\mathrm{depth} \le F.\mathrm{depth}$.
  - `kwProtocol_to_formula`: Every KW protocol *P* solving $\mathrm{KW}_f$ yields a De Morgan formula *F* computing *f* with $F.\mathrm{depth} \le P.\mathrm{depth}$.
  - `karchmer_wigderson_theorem`: Exact bidirectional depth equivalence for all $d \in \mathbb{N}$.
- **Proof Architecture & Axioms:** Direct structural induction on `DMFormula n` and `KWProtocol n` (with empty-branch bypass preserving exact depth). Axioms: `[propext, Classical.choice, Quot.sound]` (`formula_to_kwProtocol` uses only `[propext]`).

### 14. The Baker–Gill–Solovay Theorem (Relativization of **P** vs. **NP**)
- **Directory:** [`theorems/14-baker-gill-solovay-oracles/`](theorems/14-baker-gill-solovay-oracles/)
- **Historical Context:** In 1975, Theodore Baker, John Gill, and Robert Solovay established the *relativization barrier*: there exist oracles *A* with $\mathbf{P}^A = \mathbf{NP}^A$ and oracles *B* with $\mathbf{P}^B \neq \mathbf{NP}^B$, proving that no purely black-box diagonalization technique can settle **P** vs. **NP**.
- **Formalized Statements:**
  - `exists_oracle_P_eq_NP`: Relative to any **PSPACE**-complete oracle *A*, $\mathbf{P}^A = \mathbf{NP}^A = \mathbf{PSPACE}$.
  - `exists_unqueried_string` & `exists_len_exceeding_poly`: Any query list of size $< 2^n$ misses some $w \in \{0, 1\}^n$, and $n^d + d < 2^n$ for arbitrarily large *n*.
  - `exists_oracle_P_ne_NP`: For any enumeration of deterministic polynomial-time oracle machines, the stage-diagonalized oracle $B := \mathrm{bgsOracle}(\mathrm{enum})$ defeats every machine on $L_B = \{1^n : \exists w \in \{0, 1\}^n,\; B(w) = \mathrm{true}\} \in \mathbf{NP}^B$.
- **Proof Architecture & Axioms:** Explicit stage-by-stage oracle construction (`bgsStage`) with frozen-prefix stability and limit oracle `bgsOracle`. `exists_oracle_P_eq_NP` uses **zero axioms**; `exists_oracle_P_ne_NP` uses `[propext, Classical.choice, Quot.sound]`.

### 15. Lower Bounds for Parity: Depth-2 Circuits & Khrapchenko's Formula Bound
- **Directory:** [`theorems/15-parity-depth2-khrapchenko/`](theorems/15-parity-depth2-khrapchenko/)
- **Historical Context:** Because $\mathrm{PARITY}_n$ is maximally sensitive (flipping any input bit flips the output), it serves as the canonical benchmark for restricted circuit classes. Its $2^{n-1}$ depth-2 (DNF/CNF) lower bound forms the base case of the bounded-depth hierarchy, while Valery Khrapchenko (1971) established the tight quadratic lower bound $L(F) \ge n^2$ for fan-in-2 De Morgan formulas.
- **Formalized Statements:**
  - `parity_dnf_size_lower_bound` & `parity_cnf_size_lower_bound`: For every $n \ge 1$, every DNF (resp. CNF) computing $\mathrm{PARITY}_n$ has at least $2^{n-1}$ terms (resp. clauses).
  - `khrapchenko_bound`: For every De Morgan formula *F* and duplicate-free $A \subseteq F^{-1}(1)$, $B \subseteq F^{-1}(0)$, $|E(A, B)|^2 \le L(F) \cdot |A| \cdot |B|$.
  - `parity_formula_size_lower_bound`: Every De Morgan formula computing $\mathrm{PARITY}_n$ ($n \ge 1$) has at least $n^2$ leaves.
- **Proof Architecture & Axioms:** Proves single-bit sensitivity (`parity_flip`), full-variable coverage of satisfiable DNF terms, De Morgan CNF-to-DNF duality, and Khrapchenko's structural induction using a purely integer AM-GM / Cauchy–Schwarz step (`khrapchenko_step`) over `Nat`. Axioms: `[propext, Classical.choice, Quot.sound]` (`parity_flip` uses only `[propext, Quot.sound]`).

### 16. $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$ (Meyer / Berman–Hartmanis Equivalence)
- **Directory:** [`theorems/16-p-poly-eq-p-sparse/`](theorems/16-p-poly-eq-p-sparse/)
- **Historical Context:** Attributed to Albert Meyer (and recorded by Berman and Hartmanis, 1977), the equality $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$ bridges non-uniform circuit complexity and uniform oracle computation: polynomial-size advice is equivalent to polynomial-time Turing reducibility to a sparse oracle ($|S \cap \{0, 1\}^n| \le n^c + c$).
- **Formalized Statements:**
  - `adviceOracle_isSparse` & `reconstructAdvice_eq`: Every advice sequence encodes into a linearly sparse oracle ($\le 2m$ strings of length *m*) from which $a_n$ is reconstructed bit-for-bit.
  - `mem_sparseTable_iff`, `sparseTable_length_le`, `decodeTable_encodeTable`, & `encodeTable_sparseTable_poly_bound`: Compressing $S^{\le n^d + d}$ via a prefix-free binary code yields a decodable advice bitstring of polynomial length $\le n^e + e$.
  - `eval_eq_eval_sparseTable` & `p_poly_iff_p_sparse`: Exact oracle-tree simulation and full class equivalence $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$.
- **Proof Architecture & Axioms:** Concrete `List Bool` encodings (`encodePair`/`decodePair`, `encodeEntry`/`decodeTable`), explicit slice-cardinality sparsity bounds, and first-principles polynomial closure over `Nat`. Axioms: `[propext, Classical.choice, Quot.sound]` (`reconstructAdvice_eq` and `sparseTable_length_le` use only `[propext, Quot.sound]`).

### 17. The Sipser–Gács–Lautemann Theorem ($\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$)
- **Directory:** [`theorems/17-sipser-gacs-lautemann/`](theorems/17-sipser-gacs-lautemann/)
- **Historical Context:** Following Sipser (1983) and Gács (1983), Clemens Lautemann (1983) gave an elementary probabilistic covering proof placing **BPP** inside the second level of the polynomial hierarchy: a dense acceptance set $A \subseteq \{0, 1\}^m$ admits *m* XOR-translates covering the hypercube, whereas a sparse set admits none.
- **Formalized Statements:**
  - `count_vxor_eq` & `count_allTuples_pred`: Exact XOR-translation cardinality invariance and product counting over shift *k*-tuples.
  - `small_set_no_cover` & `large_set_exists_cover`: Lautemann's Covering Lemma ($k \cdot |A| < 2^m \implies$ no *k*-cover; $2^m \cdot |A^c|^k < (2^m)^k \implies$ a *k*-cover exists).
  - `lautemann_bpp_characterization` & `bpp_subset_sigma2_inter_pi2`: Concrete $m \ge 2$ parameter instantiation and $\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$.
- **Proof Architecture & Axioms:** Pure `Nat` counting over `allVecs m` and `allTuples m k` using XOR involutions and finite union bounds. Axioms: `[propext, Classical.choice, Quot.sound]` (`count_vxor_eq` uses only `[propext, Quot.sound]`).

### 18. The Valiant–Vazirani Isolation Lemma
- **Directory:** [`theorems/18-valiant-vazirani-isolation/`](theorems/18-valiant-vazirani-isolation/)
- **Historical Context:** In 1986, Leslie Valiant and Vijay Vazirani proved that **NP** reduces via randomized polynomial-time reductions to Unique-SAT (USAT): intersecting any nonempty solution set $S \subseteq \mathbb{F}_2^n$ with the kernel of a random affine map $H_{A, b}(x) = A x \oplus b : \mathbb{F}_2^n \to \mathbb{F}_2^k$ isolates a unique survivor with probability at least 1/8 when $k \approx \log_2 |S| + 2$.
- **Formalized Statements:**
  - `dot_zero_count`: For every nonzero $v \in \mathbb{F}_2^n$, exactly $2^{n-1}$ vectors satisfy $\langle a, v \rangle = 0$.
  - `hash_zero_count` & `hash_pair_zero_count`: Exact uniformity ($(2^n)^k$) and pairwise independence ($(2^{n-1})^k$) of *k*-row affine hashing.
  - `isolates_count_lower_bound` & `valiant_vazirani_isolation`: Bonferroni lower bound and exact integer isolation bound: for every nonempty $S \subseteq \mathbb{F}_2^n$, $\exists k \le n + 1$ with $|\mathrm{AllHashes}| \le 8 \cdot |\{H : |S \cap H^{-1}(0^k)| = 1\}|$.
- **Proof Architecture & Axioms:** Exact integer counting over $\mathbb{F}_2$ inner products, single- and multi-row hash families, and disjoint unique-hit events. Axioms: `[propext, Classical.choice, Quot.sound]` (`dot_xor_right` uses `[propext]`; `dot_zero_count` and `row_zero_count` use `[propext, Quot.sound]`).

### 19. Linearity Testing: The Blum–Luby–Rubinfeld (BLR) Test
- **Directory:** [`theorems/19-blr-linearity-testing/`](theorems/19-blr-linearity-testing/)
- **Historical Context:** Introduced by Blum, Luby, and Rubinfeld (1990), the 3-query linearity test ($f(x) \oplus f(y) = f(x \oplus y)$) launched property testing and underpins the Hadamard PCP. Bellare, Coppersmith, Håstad, Kiwi, and Sudan (1996) gave the sharp discrete Fourier-analytic proof establishing $\min_S \Pr_x[f(x) \neq \langle S, x \rangle] \le \Pr_{x, y}[f(x) \oplus f(y) \neq f(x \oplus y)]$.
- **Formalized Statements:**
  - `char_orthogonality_zero` & `char_orthogonality_ne_zero`: $\sum_{S \in \mathbb{F}_2^n} \chi_S(v) = 2^n$ if $v = 0$ and 0 otherwise.
  - `parseval` & `blr_third_moment`: Integer forms of Parseval ($\sum_S \widehat{F}(S)^2 = 4^n$) and the third-moment BLR identity ($\sum_S \widehat{F}(S)^3 = 2^n(4^n - 2\,\mathrm{blrFailCount}(f))$).
  - `blr_completeness` & `blr_soundness`: Linear functions have zero failures, and every $f : \mathbb{F}_2^n \to \mathbb{F}_2$ satisfies $2^n \cdot \mathrm{linearDist}(f, S^*) \le \mathrm{blrFailCount}(f)$ for some $S^* \in \mathbb{F}_2^n$.
- **Proof Architecture & Axioms:** Pure `Int` discrete Fourier analysis with zero floating point. Axioms: `[propext, Classical.choice, Quot.sound]` (`char_orthogonality_zero` uses `[propext, Quot.sound]`).

### 20. Barrington's Theorem (Width-5 Permutation Branching Programs Compute $\mathbf{NC}^1$)
- **Directory:** [`theorems/20-barringtons-theorem/`](theorems/20-barringtons-theorem/)
- **Historical Context:** In 1989, David A. Mix Barrington proved that width-5 polynomial-length permutation branching programs characterize $\mathbf{NC}^1$, exploiting the non-solvability of the symmetric group $S_5$ to represent Boolean conjunctions as commutators of 5-cycles.
- **Formalized Statements:**
  - `is5Cycle_ne_id` & `five_cycle_commutator`: Every 5-cycle $\sigma \in S_5$ is non-identity and equals a commutator $a b a^{-1} b^{-1}$ of two 5-cycles $a, b \in S_5$.
  - `barringtons_theorem`: Every fan-in-2 Boolean formula *F* (`var`, `not`, `and`, `or`) of depth *d* is $\sigma$-computed by a nonempty width-5 permutation branching program of length $\le 4^d$.
- **Proof Architecture & Axioms:** Concrete group $S_5$ (`Perm5`) with pure kernel `rfl` verification of `[cycle0, cycleB] = (0 4 1 3 2)`, zero-overhead negation via `postMul`, and De Morgan disjunctions. Completely constructive: depends only on `[propext, Quot.sound]` (zero `Classical.choice`).

### 21. Random Self-Reducibility of the Permanent (Lipton's Theorem)
- **Directory:** [`theorems/21-permanent-random-self-reducibility/`](theorems/21-permanent-random-self-reducibility/)
- **Historical Context:** Following Valiant's 1979 proof of **#P**-completeness of the permanent, Richard Lipton (1991) proved that computing the permanent on a random matrix over a finite field $\mathbb{F}_q$ ($q \ge n + 2$) is as hard as computing it on every worst-case matrix, via univariate interpolation along a random affine line $A + t R$.
- **Formalized Statements:**
  - `poly_eval_zero_of_many_roots` & `lagrange_interp_zero`: Ruffini root bound and exact Lagrange interpolation at $t = 0$ over any `FinField F`.
  - `perm_line_poly`: $t \mapsto \mathrm{perm}(A + t R)$ is a degree-$\le n$ univariate polynomial with value $\mathrm{perm}(A)$ at $t = 0$.
  - `lipton_random_self_reducibility`: For any $n + 1$ distinct nonzero points `ts` and any oracle *O*, $|\{R : \mathrm{liptonEval}(O, ts, A, R) \neq \mathrm{perm}(A)\}| \le (n + 1) \cdot |\{M : O(M) \neq \mathrm{perm}(M)\}|$.
- **Proof Architecture & Axioms:** Constructive polynomial algebra and Lagrange interpolation over `FinField F`, Laplace-expansion permanent, bijectivity of $R \mapsto A + t R$ ($t \neq 0$), and exact union bound over `allMatrices n`. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 22. The Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)
- **Directory:** [`theorems/22-full-karp-lipton/`](theorems/22-full-karp-lipton/)
- **Historical Context:** In 1980, Richard Karp and Richard Lipton proved that if **NP** has polynomial-size circuits, then the entire Polynomial Hierarchy collapses to $\mathbf{\Sigma_2^p}$. The key trick is existential guessing of a SAT circuit combined with downward self-reducibility so every witness is directly certified by evaluating the formula.
- **Formalized Statements:**
  - `searchSAT_complete` & `karp_lipton_quantifier_swap`: Constructive self-certifying quantifier swap turning $(\forall y,\; \mathrm{IsSat}(\Phi(y)))$ into $(\exists C \in \mathcal{C},\; \forall y,\; \Phi(y)(\mathrm{searchSAT}\,C\,n\,(\Phi(y))) = \mathrm{true})$.
  - `ph_collapse_of_pi2_subset_sigma2` & `karp_lipton_theorem`: $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$ collapses $\mathbf{\Sigma_k^p} = \mathbf{\Pi_k^p} = \mathbf{\Sigma_2^p}$ for all $k \ge 2$, yielding $\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$.
- **Proof Architecture & Axioms:** `Formula.eval_subst` uses `[propext]`; `searchSAT_complete` and `karp_lipton_quantifier_swap` use only `[propext, Quot.sound]` (zero `Classical.choice`); `karp_lipton_theorem` uses `[propext, Classical.choice, Quot.sound]`.

### 23. Kannan's Theorem & Meyer's Theorem
- **Directory:** [`theorems/23-kannan-and-meyer-theorems/`](theorems/23-kannan-and-meyer-theorems/)
- **Historical Context:** Albert Meyer (1980, in Karp–Lipton) proved $\mathbf{EXP} \subseteq \mathbf{P/poly} \implies \mathbf{EXP} = \mathbf{\Sigma_2^p}$ via local transition consistency of computation tableaux; Ravi Kannan (1982) proved $\forall k,\; \mathbf{\Sigma_2^p} \not\subseteq \mathbf{SIZE}(n^k)$ via a Karp–Lipton case split and the lexicographically first hard truth table.
- **Formalized Statements:**
  - `locallyConsistent_iff_eq_iterStep` & `tableau_circuit_iff_accepts`: Local 3-cell consistency uniquely characterizes a deterministic computation history.
  - `meyers_theorem`: $\mathbf{EXP} \subseteq \mathbf{P/poly} \implies \mathbf{EXP} = \mathbf{\Sigma_2^p}$.
  - `lexFirstHard_exists_unique` & `kannans_theorem`: Unique lexicographically smallest hard truth table and $\forall k,\; \exists L \in \mathbf{\Sigma_2^p} \setminus \mathbf{SIZE}(n^k)$.
- **Proof Architecture & Axioms:** `locallyConsistent_iff_eq_iterStep`, `tableau_circuit_iff_accepts`, and `meyers_theorem` use only `[propext, Quot.sound]` (zero `Classical.choice`); `lexFirstHard_exists_unique` and `kannans_theorem` use `[propext, Classical.choice, Quot.sound]`.

### 24. Mahaney's Theorem (Sparse **NP**-Hard Sets Imply $\mathbf{P} = \mathbf{NP}$)
- **Directory:** [`theorems/24-mahaneys-theorem/`](theorems/24-mahaneys-theorem/)
- **Historical Context:** In 1982, Stephen R. Mahaney resolved the Berman–Hartmanis conjecture for sparse sets: if any sparse set is **NP**-hard under polynomial-time many-one reductions ($\le_m^p$), then $\mathbf{P} = \mathbf{NP}$.
- **Formalized Statements:**
  - `exists_max_witness` & `pruneOne_spec`: Largest-witness characterization and exact soundness of collision-or-sparsity interval pruning without querying *S*.
  - `mahaney_search_correct` & `mahaneys_theorem`: *n* rounds of `pruneToK ∘ splitAll` isolate the maximal witness into $\le K$ singletons in deterministic polynomial time, yielding $\mathbf{P} = \mathbf{NP}$.
- **Proof Architecture & Axioms:** Concrete interval-pruning algorithm (`mahaneySearch`) over half-open `Nat` intervals `[lo, hi)`. Axioms: `[propext, Classical.choice, Quot.sound]` (`exists_max_witness` uses `[propext, Quot.sound]`).

### 25. Deterministic Communication Complexity: The Log-Rank Lower Bound
- **Directory:** [`theorems/25-communication-log-rank/`](theorems/25-communication-log-rank/)
- **Historical Context:** Kurt Mehlhorn and Erik M. Schmidt (1982) proved $D(f) \ge \lceil \log_2 \mathrm{rank}_F(M_f) \rceil$ over every field *F*, launching algebraic communication complexity and inspiring the Log-Rank Conjecture (Lovász–Saks 1988).
- **Formalized Statements:**
  - `protocol_hasRankLe_oneLeaves` & `log_rank_lower_bound`: Every deterministic protocol *P* induces a rank-$\mathrm{oneLeaves}(P)$ factorization of $M_f$, forcing $R \le 2^{\mathrm{depth}(P)}$.
  - `identity_not_rank_lt` & `eq_log_rank_lower_bound`: Gaussian-elimination Schur-complement proof that $\mathrm{rank}_F(I_N) = N$ over any field *F*, giving $D(\mathrm{EQ}_n) \ge n$ via $\mathbb{F}_2$.
- **Proof Architecture & Axioms:** `protocol_hasRankLe_oneLeaves` uses only `[propext, Quot.sound]` (zero `Classical.choice`); `log_rank_lower_bound`, `identity_not_rank_lt`, and `eq_log_rank_lower_bound` use `[propext, Classical.choice, Quot.sound]`.

### 26. Randomized Communication Complexity: Equality & Newman's Theorem
- **Directory:** [`theorems/26-randomized-comm-newman/`](theorems/26-randomized-comm-newman/)
- **Historical Context:** Public-coin inner-product hashing reduces Equality $\mathrm{EQ}_n$ from *n* deterministic bits to $O(1)$ randomized bits; Ilan Newman (1991) proved that public coins can always be converted to private coins at an additive cost of only $O(\log n)$ communication bits.
- **Formalized Statements:**
  - `eq_pub_completeness`, `eq_pub_soundness`, & `eq_pub_amplified`: 1-bit public-coin $\mathrm{EQ}_n$ has error 0 on equal inputs and exact error 1/2 on unequal inputs ($2^{-k}$ with *k* bits).
  - `sum_weight_allTuples` & `chernoff_one_twelfth`: Exact integer MGF identity and pure-`Nat` exponential Chernoff bound using weight $4^{\mathrm{err}(T)}$ and $2 \cdot 125 < 256$.
  - `newmans_theorem` & `newmans_theorem_nbit`: Any public-coin protocol on $\{0, 1\}^n \times \{0, 1\}^n$ with error $\le 1/12$ reduces to a fixed table *T* of $6n + 3$ strings ($O(\log n)$ private random bits) with error $< 1/3$ on every input.
- **Proof Architecture & Axioms:** Pure `Nat` probabilistic method with zero real analysis or floating point. Axioms: `[propext, Classical.choice, Quot.sound]` (`eq_pub_completeness` and `sum_weight_allTuples` use `[propext, Quot.sound]`).

### 27. The Cook–Levin Theorem (SAT and 3SAT are **NP**-Complete)
- **Directory:** [`theorems/27-cook-levin-theorem/`](theorems/27-cook-levin-theorem/)
- **Historical Context:** Independently proved by Stephen Cook (1971) and Leonid Levin (1973), the Cook–Levin Theorem established SAT and 3SAT as the first **NP**-complete problems, launching modern structural complexity theory.
- **Formalized Statements:**
  - `cnfTo3CNF_is3CNF`, `cnfTo3CNF_clause_bound`, & `cnfTo3CNF_equisatisfiable`: Linear-blowup Tseitin clause-splitting reduction from arbitrary CNF to equisatisfiable 3-CNF.
  - `tableauToCNF_size_poly`, `cook_levin_sat`, & `cook_levin_3sat`: Polynomial-size CNF and 3-CNF encodings of any nondeterministic local-window computation tableau `LocalTableauSpec A T W`, proving exact equisatisfiability.
- **Proof Architecture & Axioms:** Concrete `CNF`/`Clause`/`Lit` evaluators, injective cell variable indexing, and five explicit clause families. Axioms: `[propext, Classical.choice, Quot.sound]` (`cnfTo3CNF_is3CNF` uses `[propext, Quot.sound]`).

### 28. TQBF is **PSPACE**-Complete & Tree Evaluation Space Recursion
- **Directory:** [`theorems/28-tqbf-pspace-complete/`](theorems/28-tqbf-pspace-complete/)
- **Historical Context:** Larry Stockmeyer and Albert Meyer (1973) proved TQBF is **PSPACE**-complete by combining Savitch's midpoint recursion with universal quantification over fresh configuration pairs to prevent exponential formula blowup.
- **Formalized Statements:**
  - `evalSpace_le_size`: Recursive DFS evaluation of any QBF uses stack space $\le |\varphi|$ ($\mathrm{TQBF} \in \mathbf{PSPACE}$).
  - `reachQBF_size_linear`, `reachQBF_sound_complete`, & `tqbf_pspace_hard`: Universal-quantifier reuse encodes $2^k$-step reachability over *n*-bit configurations in a QBF of size linear in *k*, deciding start-to-target reachability.
- **Proof Architecture & Axioms:** Bit-vector block quantifiers (`forallVec`, `existsVec`, `eqVec`) and disjoint environment writes. `evalSpace_le_size` and `reachQBF_size_linear` use `[propext, Quot.sound]`; `reachQBF_sound_complete` and `tqbf_pspace_hard` use `[propext, Classical.choice, Quot.sound]`.

### 29. CVP is **P**-Complete & the Class **NC**
- **Directory:** [`theorems/29-cvp-p-complete-and-nc/`](theorems/29-cvp-p-complete-and-nc/)
- **Historical Context:** Richard Ladner (1975) proved the Circuit Value Problem (CVP) is **P**-complete; Allan Borodin (1977) related circuit depth to deterministic space ($\mathbf{NC}^k \subseteq \mathbf{DSPACE}(O(\log^k n))$); Nicholas Pippenger (1979) introduced the parallel hierarchy **NC**.
- **Formalized Statements:**
  - `tableauCircuit_size_le` & `cvp_p_hard`: Explicit $1 + W + 32WT$-gate acyclic circuit simulating *T* steps of any width-*W* deterministic local-window transition.
  - `borodin_depth_to_space`: Every fan-in-2 tree circuit satisfies `C.evalSpace = C.depth + 1`.
  - `balancedOr_depth`, `balancedOr_correct`, `balancedParity_depth`, & `balancedParity_correct`: Explicit $\mathbf{NC}^1$ balanced binary-tree circuits of depth $k = \log_2 N$ (OR) and $3k$ (PARITY).
- **Proof Architecture & Axioms:** Modular 4-gate mux, 14-gate 2-input, and 32-gate 3-input lookup gadgets. `borodin_depth_to_space` uses only `[propext]`; all $\mathbf{NC}^1$ theorems use `[propext, Quot.sound]`; `cvp_p_hard` uses `[propext, Classical.choice, Quot.sound]`.

### 30. Average-Case Complexity: Levin's Average-**P**, **DistNP** & Domination
- **Directory:** [`theorems/30-average-case-levin-distnp/`](theorems/30-average-case-levin-distnp/)
- **Historical Context:** Leonid Levin (1986) founded structural average-case complexity by showing that naive expected polynomial time fails under quadratic slowdown, introducing polynomial-on-average time, distributional problems (**DistNP**), and dominated average-case reductions (further developed by Ben-David–Chor–Goldreich–Luby 1992 and Impagliazzo 1995).
- **Formalized Statements:**
  - `naive_exp_not_closed_under_squaring`: Concrete distribution and runtime with $\mathbb{E}[T] < 2$ yet $\mathbb{E}[T^2] > 2^n$.
  - `levin_closed_under_power`, `levin_closed_under_add`, & `levin_closed_under_mul`: Exact integer formulation of Levin's **AvgP** is closed under polynomial powers, sums, and products.
  - `dominated_expectation_transfer`, `avgReduction_preserves_levinAvgPoly`, `domination_trans`, & `avgReduction_trans`: Fiber-partition expectation transfer under *K*-domination, preservation of **AvgP** under average-case reductions, and transitivity of domination and reductions.
- **Proof Architecture & Axioms:** Pure `Nat` weighted distributions with zero floating point. **100% constructive**: zero `Classical.choice` across all 8 theorems (`[propext, Quot.sound]`; `levin_closed_under_power` uses only `[propext]`).

### 31. $\mathrm{PARITY} \notin \mathbf{AC}^0$ (Smolensky's Polynomial Method over $\mathbb{F}_3$)
- **Directory:** [`theorems/31-parity-not-in-ac0/`](theorems/31-parity-not-in-ac0/)
- **Historical Context:** Following Ajtai (1983), Furst–Saxe–Sipser (1984), and Håstad's Switching Lemma (1986), Alexander Razborov (1987) and Roman Smolensky (1987) introduced the algebraic polynomial method over $\mathbb{F}_3$ to prove exponential size lower bounds for $\mathbf{AC}^0$ (and $\mathbf{AC}^0[3]$) computing $\mathrm{PARITY}_n$.
- **Formalized Statements:**
  - `monom_eq_parity_mul_compl` & `every_fn_is_poly`: Sign-hypercube complement identity $y_I(x) = \mathrm{PARITY}_n(x) \cdot y_{\overline{I}}(x)$ and exact multilinear interpolation of every $f : \{0, 1\}^n \to \mathbb{F}_3$.
  - `smolensky_degree_reduction` & `smolensky_agreement_bound`: Any degree-$\le d$ $\mathbb{F}_3$-polynomial agreeing with $\mathrm{PARITY}_n$ on *S* collapses all functions on *S* to degree $\le \lfloor n/2 \rfloor + d$, forcing $|S| \le \sum_{k \le \lfloor n/2 \rfloor + d} \binom{n}{k}$.
  - `parity_not_in_ac0`: Probabilistic-polynomial averaging extracts a fixed low-degree polynomial exceeding Smolensky's agreement bound, excluding $\mathrm{PARITY}_n$ from $\mathbf{AC}^0$.
- **Proof Architecture & Axioms:** Pure `Z3 := Fin 3` multilinear algebra, constructive indicator interpolation, and finite surjection pigeonhole counting. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 32. Interactive Proofs: $\mathrm{GNI} \in \mathbf{IP}$, $\mathbf{IP} \subseteq \mathbf{PSPACE}$ & $\mathbf{MIP} \subseteq \mathbf{NEXP}$
- **Directory:** [`theorems/32-ip-gni-pspace-mip/`](theorems/32-ip-gni-pspace-mip/)
- **Historical Context:** Introduced by Goldwasser–Micali–Rackoff (1985), Babai (1985), Goldreich–Micali–Wigderson (1986), and Ben-Or–Goldwasser–Kilian–Wigderson (1988), interactive and multi-prover proofs revealed that randomness and interaction capture **PSPACE** (Shamir 1992) and **NEXP** (Babai–Fortnow–Lund 1991).
- **Formalized Statements:**
  - `gni_ip_completeness` & `gni_ip_soundness`: Private-coin GNI protocol has completeness 1 when $G_0 \not\cong G_1$ and exact soundness 1/2 when $G_0 \cong G_1$.
  - `evalWithProver_le_opt`, `optAcceptCount_achieved`, & `ip_evalSpace_eq_depth`: Alternating game-tree optimal acceptance count equals the maximum over all prover strategies and is evaluated in stack space equal to interaction depth ($\mathbf{IP} \subseteq \mathbf{PSPACE}$).
  - `mip_in_nexp_witness`: Exact characterization of two-prover MIP acceptance via exponential-size deterministic strategy tables ($\mathbf{MIP} \subseteq \mathbf{NEXP}$).
- **Proof Architecture & Axioms:** Explicit permutation involution for GNI soundness and inductive game-tree DFS evaluation. `ip_evalSpace_eq_depth` uses only `[propext]`; `evalWithProver_le_opt`, `optAcceptCount_achieved`, and `mip_in_nexp_witness` use `[propext, Quot.sound]`; GNI theorems use `[propext, Classical.choice, Quot.sound]`.

### 33. Public Coins: Goldwasser–Sipser Set Lower-Bound Protocol & $\mathrm{GNI} \in \mathbf{AM}$
- **Directory:** [`theorems/33-goldwasser-sipser-gni-am/`](theorems/33-goldwasser-sipser-gni-am/)
- **Historical Context:** Shafi Goldwasser and Michael Sipser (1986) proved that public coins match private coins ($\mathbf{IP}[k] \subseteq \mathbf{AM}[k+2]$) via the pairwise-independent hashing Set Lower-Bound Protocol, placing $\mathrm{GNI} \in \mathbf{AM}$ in two public-coin messages.
- **Formalized Statements:**
  - `gs_small_set_soundness` & `gs_large_set_completeness`: Cleared-denominator union-bound soundness ($\Pr \le |S|/M$) and Bonferroni inclusion–exclusion completeness ($\Pr \ge |S|/M - |S|(|S|-1)/(2M^2)$) for any pairwise-independent hash family.
  - `gs_protocol_gap`: At $M = 2K$, sets of size *K* hit with probability $\ge 3/8$ while sets of size $\le K/2$ hit with probability $\le 1/4$.
  - `gni_orbit_dichotomy`: Deduplicated union of isomorphism orbits $O_0 \cup O_1$ has size $2P$ when $G_0 \not\cong G_1$ vs. *P* when $G_0 \cong G_1$.
- **Proof Architecture & Axioms:** Exact integer counting over duplicate-free lists. `gs_small_set_soundness` uses only `[propext, Quot.sound]`; the remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 34. Zero-Knowledge Proofs for Graph Isomorphism (**PZK**) & 3-Colouring (**CZK**)
- **Directory:** [`theorems/34-zero-knowledge-gi-3col/`](theorems/34-zero-knowledge-gi-3col/)
- **Historical Context:** Goldwasser, Micali, and Rackoff (1985) introduced zero-knowledge proofs; Goldreich, Micali, and Wigderson (1986/1991) constructed a Perfect Zero-Knowledge protocol for Graph Isomorphism and a Computational Zero-Knowledge protocol for **NP**-complete 3-Colouring, showing that every language in **NP** has a zero-knowledge proof assuming commitments exist.
- **Formalized Statements:**
  - `gi_zk_completeness`, `gi_zk_soundness`, & `gi_perfect_zero_knowledge`: Completeness 1, soundness $\le 1/2$, and exact real-vs.-simulator transcript-count equality for $\mathrm{GI} \in \mathbf{PZK}$.
  - `col3_zk_completeness`, `col3_zk_soundness`, & `col3_edge_view_uniform`: Completeness 1, per-round rejection probability $\ge 1/|E|$ on non-3-colourable graphs, and exact 1-out-of-6 $S_3$ uniformity of revealed edge colour pairs for $\mathrm{3COL} \in \mathbf{CZK}$.
- **Proof Architecture & Axioms:** Explicit `Fin n` permutation group bijection for GI simulation and concrete 6-element $S_3$ enumeration for 3-colouring. `col3_zk_completeness` uses only `[propext]`; `gi_zk_completeness` and `gi_zk_soundness` use `[propext, Quot.sound]`; simulator and soundness theorems use `[propext, Classical.choice, Quot.sound]`.

### 35. The Sum-Check Protocol & Shamir's Theorem ($\mathbf{IP} = \mathbf{PSPACE}$)
- **Directory:** [`theorems/35-sum-check-protocol-ip-pspace/`](theorems/35-sum-check-protocol-ip-pspace/)
- **Historical Context:** Lund, Fortnow, Karloff, and Nisan (1990) introduced the algebraic Sum-Check Protocol to prove $\mathbf{PH} \subseteq \mathbf{IP}$; Adi Shamir (1992) added a degree-1 linearization operator to prevent degree blowup in TQBF arithmetization, proving $\mathbf{IP} = \mathbf{PSPACE}$.
- **Formalized Statements:**
  - `upoly_root_bound`: Constructive Ruffini-division proof that any nonzero degree-$\le d$ univariate polynomial over any `FinField F` has at most *d* roots.
  - `sumcheck_completeness` & `sumcheck_soundness`: The *n*-round Sum-Check Protocol accepts the honest prover on all $|F|^n$ challenges and rejects any false claim with probability $\ge 1 - nd/|F|$ against arbitrary degree-$\le d$ provers.
  - `shamir_linearization`: Degree-1 linearization $L(f)(X) = f(0) + (f(1) - f(0))X$ preserves Boolean evaluations while resetting individual degree to $\le 1$.
- **Proof Architecture & Axioms:** Recursive multivariate polynomials `MPoly F n` over `FinField F`. `shamir_linearization` uses only `[propext]`; `sumcheck_completeness` uses `[propext, Quot.sound]`; `upoly_root_bound` and `sumcheck_soundness` use `[propext, Classical.choice, Quot.sound]`.

### 36. Toda's Theorem: Modulus-Amplifying Polynomials & $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$
- **Directory:** [`theorems/36-toda-polynomial-mod-amplification/`](theorems/36-toda-polynomial-mod-amplification/)
- **Historical Context:** Seinosuke Toda (1991, 1998 Gödel Prize) proved that a single counting query captures the entire Polynomial Hierarchy ($\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$), combining Valiant–Vazirani isolation ($\mathbf{PH} \subseteq \mathbf{BP}\cdot\oplus\mathbf{P}$) with a nonnegative modulus-amplifying polynomial.
- **Formalized Statements:**
  - `todaPoly_mod_zero`, `todaPoly_mod_neg_one`, `todaIter_even`, & `todaIter_odd`: Exact quadratic modulus squaring of $T(x) = 3x^4 + 4x^3$ over `Nat`, amplifying parity mod 2 to exact congruences modulo $2^{2^r}$.
  - `toda_exact_odd_count_recovery`, `bp_oplus_in_p_sharpp`, & `toda_theorem`: Exact recovery of the odd-parity branch count $(M - S \bmod M) \bmod M$ from a single **#P** sum *S*, yielding $\mathbf{BP}\cdot\oplus\mathbf{P} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$ and $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$.
- **Proof Architecture & Axioms:** Pure `Nat` polynomial factorization preserving **#P** nonnegativity. `toda_theorem` uses **zero axioms**; `todaPoly_mod_zero` and `todaIter_even` use `[propext]`; `todaPoly_mod_neg_one` and `todaIter_odd` use `[propext, Quot.sound]`; recovery/decision use `[propext, Classical.choice, Quot.sound]`.

### 37. Yao's Minimax Principle & Distributional Query Complexity
- **Directory:** [`theorems/37-yao-minimax-principle/`](theorems/37-yao-minimax-principle/)
- **Historical Context:** Building on John von Neumann's (1928) Minimax Theorem, Andrew Yao (1977) established the minimax principle linking randomized worst-case complexity to deterministic distributional complexity, powering randomized lower bounds across query, communication, and streaming models.
- **Formalized Statements:**
  - `yao_minimax_easy` & `saddle_point_minimax`: Cleared-denominator Yao's Minimax Principle over finite weighted distributions (`Dist`) and exact saddle-point equilibrium value equality.
  - `or_det_onehot_sum_ge` & `or_rand_query_lower_bound`: Every deterministic decision tree computing $\mathrm{OR}_n$ makes $\ge n(n+1)/2$ total queries on the *n* one-hot inputs, so every zero-error randomized algorithm makes $\ge (n+1)/2$ expected queries.
- **Proof Architecture & Axioms:** Exact integer-weighted distributions and structural induction on `DTree n`. `saddle_point_minimax` uses only `[propext, Quot.sound]`; `yao_minimax_easy`, `or_det_onehot_sum_ge`, and `or_rand_query_lower_bound` use `[propext, Classical.choice, Quot.sound]`.

### 38. The Razborov–Rudich Natural Proofs Barrier
- **Directory:** [`theorems/38-razborov-rudich-natural-proofs/`](theorems/38-razborov-rudich-natural-proofs/)
- **Historical Context:** Alexander Razborov and Steven Rudich (1997, 2007 Gödel Prize) proved that no natural combinatorial proof (constructive, large, and useful) can prove super-polynomial circuit lower bounds against **P/poly** if strong pseudorandom generators—and hence Goldreich–Goldwasser–Micali (1986) PRFs—exist.
- **Formalized Statements:**
  - `natural_property_breaks_prf`: Any $\delta$-large natural property useful against a circuit class containing a PRF family distinguishes it from uniform random truth tables with advantage $\ge \delta$.
  - `hybrid_triangle_inequality`, `exists_hybrid_gap`, & `razborov_rudich_barrier`: Exact hybrid-walk triangle inequality and averaging extracting an adjacent hybrid step $i < m$ with distinguishing advantage $\ge \delta / m$.
- **Proof Architecture & Axioms:** Pure `Nat` counting over `allBits N` and GGM tree `ggmEval`. **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 39. The Exponential-Length Hadamard PCP ($\mathbf{NP} \subseteq \mathbf{PCP}(\mathrm{poly}(n), O(1))$)
- **Directory:** [`theorems/39-hadamard-pcp/`](theorems/39-hadamard-pcp/)
- **Historical Context:** Arora, Lund, Motwani, Sudan, and Szegedy (1992/1998, 2001 Gödel Prize) built the PCP Theorem atop the constant-query Walsh–Hadamard PCP, combining BLR linearity testing (Theorem 19) with local self-correction, Freivalds outer-product consistency, and random linear combinations of quadratic constraints.
- **Formalized Statements:**
  - `self_correct_soundness`: The 2-query self-corrector $f(r) \oplus f(x \oplus r)$ fails to recover $\langle u, x \rangle$ on at most $2 \cdot \mathrm{linearDist}(f, u)$ choices of $r \in \mathbb{F}_2^n$.
  - `outer_product_completeness` & `outer_product_soundness`: Checking $\langle r, W s \rangle = \langle r, u \rangle \land \langle s, u \rangle$ accepts with probability 1 when $W = u \otimes u$ and rejects on at least $4^n/4$ pairs $(r, s)$ whenever $W \neq u \otimes u$.
  - `quad_system_completeness` & `quad_system_soundness`: Random linear combinations accept valid quadratic systems with probability 1 and reject invalid ones with exact probability 1/2.
- **Proof Architecture & Axioms:** Exact $\mathbb{F}_2$ hypercube counting and XOR-translation invariance. `outer_product_completeness` uses `[propext]`; `quad_system_completeness` uses `[propext, Quot.sound]`; soundness theorems use `[propext, Classical.choice, Quot.sound]`.

### 40. The Nisan–Wigderson PRG & Hardness vs. Randomness
- **Directory:** [`theorems/40-nisan-wigderson-prg/`](theorems/40-nisan-wigderson-prg/)
- **Historical Context:** Yao (1982) established the distinguisher-to-next-bit-predictor equivalence, and Nisan and Wigderson (1994) combined it with combinatorial designs of small pairwise overlap to construct pseudorandom generators from hard Boolean functions, launching modern derandomization.
- **Formalized Statements:**
  - `yaoPred_pointwise` & `yao_distinguisher_to_predictor`: Exact pointwise next-bit predictor bias identity and *m*-step hybrid reduction extracting a coordinate $i < m$ with gap $\ge \varepsilon / m$.
  - `nw_overlap_dependence` & `nw_averaging_hard_function`: Fixing all $d - \ell$ seed bits outside $S_i$ leaves every other NW output bit $j \neq i$ depending on at most *a* bits of the active input *x*, and averaging yields a fixed outside assignment approximating $f(x)$.
- **Proof Architecture & Axioms:** `yaoPred_pointwise` and `yao_distinguisher_to_predictor` are constructive (`[propext, Quot.sound]`); NW design projection and averaging use `[propext, Classical.choice, Quot.sound]`.

### 41. Huang's Sensitivity Theorem ($s(f) \ge \sqrt{\deg(f)}$)
- **Directory:** [`theorems/41-huangs-sensitivity-theorem/`](theorems/41-huangs-sensitivity-theorem/)
- **Historical Context:** Resolving the 30-year Sensitivity Conjecture (Nisan–Szegedy 1994) via the Gotsman–Linial (1992) hypercube reduction, Hao Huang (2019) proved $\Delta(G[H]) \ge \sqrt{n}$ for every induced subgraph of $Q_n$ on $> 2^{n-1}$ vertices using a recursively signed adjacency matrix $A_n$ with $A_n^2 = n I_{2^n}$.
- **Formalized Statements:**
  - `huangMat_symm` & `huangMat_sq`: Huang's signed *n*-cube adjacency matrix $A_n$ is symmetric, supported on Hamming-1 edges with entries in $\{-1, 0, 1\}$, and satisfies $A_n^2 = n \cdot I_{2^n}$ over $\mathbb{Z}$.
  - `huang_induced_max_degree_sq`: Any nonzero vector *v* supported on *H* with $n \cdot v(x)^2 \le ((A_n|_H v)(x))^2$ forces a vertex $x^* \in H$ with $\deg_{G[H]}(x^*)^2 \ge n$.
  - `gotsman_linial_reduction`: Nonzero top Fourier coefficient implies $|H_+| > 2^{n-1} \lor |H_-| > 2^{n-1}$, and $\deg_{G[H_\pm]}(x) \le s(f, x)$ for every $x \in H_\pm$.
- **Proof Architecture & Axioms:** Pure `Int` matrix algebra and hypercube induction. `huangMat_symm` uses `[propext, Quot.sound]`; the remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 42. The Polynomial Method in Query Complexity
- **Directory:** [`theorems/42-polynomial-method-query-complexity/`](theorems/42-polynomial-method-query-complexity/)
- **Historical Context:** Nisan and Szegedy (1994) proved $\deg(f) \le D(f)$ for deterministic decision trees, and Beals, Buhrman, Cleve, Mosca, and de Wolf (1998/2001) proved that the acceptance probability of any *T*-query quantum algorithm has multilinear degree at most $2T$.
- **Formalized Statements:**
  - `polyMul_deg_le` & `dtree_to_poly_deg_le`: Multilinear product degree subadditivity (via $x_i^2 = x_i$) and exact representation of every depth-*d* deterministic decision tree by a degree-$\le d$ integer multilinear polynomial.
  - `or_deg_eq_n` & `or_det_query_ge_n`: Alternating hypercube sum proves $\deg(\mathrm{OR}_n) = n$ and hence $D(\mathrm{OR}_n) \ge n$ for all $n \ge 1$.
  - `quantum_query_deg_le_2T`: Any sum of squares of degree-$\le T$ basis-state amplitude polynomials is represented identically on $\{0, 1\}^n$ by a multilinear polynomial of degree $\le 2T$.
- **Proof Architecture & Axioms:** Exact `Int` multilinear algebra with bitwise-OR exponent reduction. `polyMul_deg_le` uses `[propext, Quot.sound]`; the remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 43. The Goldreich–Levin Hardcore Predicate Theorem
- **Directory:** [`theorems/43-goldreich-levin-hardcore/`](theorems/43-goldreich-levin-hardcore/)
- **Historical Context:** Oded Goldreich and Leonid A. Levin (STOC 1989) proved that every one-way function *f* admits a universal hardcore predicate via $g(x, r) = (f(x), r)$ and $\langle x, r \rangle \bmod 2$, introducing Hadamard list decoding via Fourier analysis over $\mathbb{F}_2^n$.
- **Formalized Statements:**
  - `parseval_hadamard` & `goldreich_levin_list_bound`: Exact integer Walsh–Hadamard Parseval ($\sum_x |\widehat{P}(x)|^2 = 4^n$) and list-size bound $|L_\varepsilon| \cdot \mathrm{num}^2 \le \mathrm{den}^2$ ($|L_\varepsilon| \le 1/\varepsilon^2$).
  - `prefixMass_split` & `gl_level_width_bound`: Exact prefix-splitting Fourier mass conservation and $(\mathrm{den}/\mathrm{num})^2$ tree-pruning width bound at every depth $k \le n$.
  - `predictor_bias_implies_heavy`: Any predictor agreeing with $r \mapsto \langle x, r \rangle$ on $\ge (\frac{1}{2} + \frac{\varepsilon}{2}) 2^n$ inputs places $x \in L_\varepsilon$.
- **Proof Architecture & Axioms:** Pure `Int`/`Nat` Walsh–Hadamard algebra over `allVecs n`. `prefixMass_split` and `predictor_bias_implies_heavy` use `[propext, Quot.sound]`; Parseval and list/width bounds use `[propext, Classical.choice, Quot.sound]`.

### 44. The Erdős–Rado Sunflower Lemma & Monotone Approximation Framework
- **Directory:** [`theorems/44-sunflower-lemma-monotone-circuits/`](theorems/44-sunflower-lemma-monotone-circuits/)
- **Historical Context:** Paul Erdős and Richard Rado (1960) proved that every family of more than $k!(p-1)^k$ sets of size $\le k$ contains a *p*-petal sunflower; Alexander Razborov (1985) used it to power his method of approximations and prove the first super-polynomial monotone circuit lower bound for CLIQUE.
- **Formalized Statements:**
  - `pigeonhole_hitting_set` & `erdos_rado_sunflower`: Hitting-set pigeonhole principle and full induction proving that any extensionally distinct (`SetDistinct`) family of duplicate-free sets of size $\le k$ with $k!(p-1)^k < |\mathcal{F}|$ contains a *p*-petal sunflower.
  - `razborov_approximation_bound`: Gate-by-gate monotone approximation error accumulation bounding total misclassified inputs by $s \cdot E$ for an *s*-gate circuit.
- **Proof Architecture & Axioms:** Greedy maximal pairwise-disjoint extraction (`greedyDisjoint`), extensional distinctness (`SetDistinct`) preserving injectivity under element erasure, and sunflower lifting. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 45. The Nondeterministic Time Hierarchy Theorem (Žák's Lazy Diagonalization)
- **Directory:** [`theorems/45-nondeterministic-time-hierarchy/`](theorems/45-nondeterministic-time-hierarchy/)
- **Historical Context:** Because **NTIME** is not known to be closed under complementation, Cook (1973), Seiferas–Fischer–Meyer (1978), and Stanislav Žák (1983) separated nondeterministic time classes via translational padding and lazy diagonalization across exponentially growing intervals.
- **Formalized Statements:**
  - `searchWitness_decides_naccepts` & `zak_interval_contradiction`: Constructive $2^t$-step deterministic witness search and Žák's interval shift-and-flip contradiction without complement closure.
  - `zakLang_in_ntime`, `zakLang_not_in_ntime`, `ntime_hierarchy_general`, & `ntime_hierarchy_poly`: General separation $\mathbf{NTIME}(T_1) \subsetneq \mathbf{NTIME}(T_2)$ whenever $T_1(n+1) \le T_2(n)$ and $T_2$ is unbounded, instantiated to separate $\mathbf{NTIME}(n^a) \subsetneq \mathbf{NTIME}(n^b)$ for all integers $1 \le a < b$.
- **Proof Architecture & Axioms:** Computable block lookup (`findBlock`), explicit verifier `zakVerifier`, and `ZakSchedule`. `zakLang_in_ntime` uses **zero axioms**; `zak_interval_contradiction` and `zakLang_not_in_ntime` use `[propext, Quot.sound]`; hierarchy existence theorems use `[propext, Classical.choice, Quot.sound]`.

### 46. The Alon–Chung Expander Mixing Lemma & Random-Walk **RP** Amplification
- **Directory:** [`theorems/46-expander-mixing-lemma-rp/`](theorems/46-expander-mixing-lemma-rp/)
- **Historical Context:** Noga Alon and Fan R. K. Chung (1988) proved the Expander Mixing Lemma quantifying edge pseudorandomness in *d*-regular spectral expanders; Ajtai, Komlós, and Szemerédi (1987) introduced expander random walks for randomness-efficient **RP** amplification.
- **Formalized Statements:**
  - `cauchy_schwarz_int`, `zeroMeanVec_sum`, & `zeroMeanVec_norm_sq`: Exact integer Lagrange Cauchy–Schwarz inequality and orthogonal zero-mean indicator decomposition with $\|v_S^\perp\|_2^2 = n |S|(n - |S|)$.
  - `expander_mixing_lemma` & `expander_mixing_standard`: Exact integer Alon–Chung bound $(n \cdot e(S, T) - d |S||T|)^2 \le \lambda^2 |S|(n - |S|)|T|(n - |T|) \le \lambda^2 n^2 |S||T|$.
  - `rp_one_step_bad_edges` & `rp_walk_amplification`: One-step bad-set edge contraction $n \cdot e(B, B) \le d |B|^2 + \lambda |B|(n - |B|)$ and exponential *t*-step walk decay.
- **Proof Architecture & Axioms:** Pure `Int`/`Nat` spectral algebra with zero floating point. `zeroMeanVec_sum`, `zeroMeanVec_norm_sq`, and `rp_walk_amplification` use `[propext, Quot.sound]`; mixing and contraction theorems use `[propext, Classical.choice, Quot.sound]`.

### 47. Håstad's Switching Lemma & Canonical Decision Trees
- **Directory:** [`theorems/47-hastad-switching-lemma/`](theorems/47-hastad-switching-lemma/)
- **Historical Context:** Johan Håstad (STOC 1986) proved the Switching Lemma to establish optimal $2^{\Omega(n^{1/(d-1)})}$ lower bounds for depth-*d* $\mathbf{AC}^0$ circuits computing $\mathrm{PARITY}_n$; Alexander Razborov (1995) introduced the celebrated injective encoding proof.
- **Formalized Statements:**
  - `dt_to_dnf_correct`, `dt_to_dnf_width`, `dt_to_cnf_correct`, & `dt_to_cnf_width`: Every depth-*s* decision tree is computed identically by both an *s*-DNF and an *s*-CNF.
  - `eval_restrictDNF`: Exact soundness of applying partial restrictions to DNFs.
  - `razborov_switching_encoding_bound` & `hastad_switching_lemma`: Any bad-restriction family admitting an invertible canonical-tree encoding into `Target × Fin (4 * w)^s` satisfies $|\mathrm{Bad}| \le |\mathrm{Target}| \cdot (4w)^s$.
- **Proof Architecture & Axioms:** `eval_restrictDNF` uses `[propext]`; all DNF/CNF switching theorems use `[propext, Quot.sound]` (zero `Classical.choice`); encoding counting bounds use `[propext, Classical.choice, Quot.sound]`.

### 48. Low-Degree Testing & Local Self-Correction (Rubinfeld–Sudan)
- **Directory:** [`theorems/48-low-degree-testing-rubinfeld-sudan/`](theorems/48-low-degree-testing-rubinfeld-sudan/)
- **Historical Context:** Ronitt Rubinfeld and Madhu Sudan (1996) and Sanjeev Arora and Madhu Sudan (1997) established low-degree testing and local self-correction for multivariate polynomials over finite fields, powering PCPs and Reed–Muller locally decodable codes.
- **Formalized Statements:**
  - `upoly_root_bound`: Constructive Ruffini-division proof that any degree-$\le d$ polynomial over `FinField F` vanishing on $> d$ distinct points is identically zero.
  - `self_correct_completeness` & `poly_self_correct_soundness`: Querying an oracle *f* (at distance $\Delta$ from *P*) along a random affine line $x + t_i \cdot h$ and Lagrange-interpolating at $t = 0$ fails on at most $|\mathrm{ts}| \cdot \Delta$ directions *h*.
  - `low_degree_unique_decoding`: Any oracle within distance $< D / 2$ of two polynomials of minimum distance $\ge D$ uniquely identifies $P_1 = P_2$.
- **Proof Architecture & Axioms:** `self_correct_completeness` uses **zero axioms**; `upoly_root_bound` uses `[propext, Quot.sound]`; soundness and unique decoding use `[propext, Classical.choice, Quot.sound]`.

### 49. Valiant's Theorem: Permanent, Cycle Covers & XOR Gadget Cancellation
- **Directory:** [`theorems/49-valiant-permanent-sharpp/`](theorems/49-valiant-permanent-sharpp/)
- **Historical Context:** Leslie G. Valiant (1979) introduced **#P** and proved that computing the permanent of $\{0, 1\}$-matrices (counting cycle covers / bipartite perfect matchings) is **#P**-complete; Ben-Dor and Halevi (1993) simplified the reduction via small integer XOR gadgets.
- **Formalized Statements:**
  - `allPerms_length` & `perm_zero_one_eq_count`: Explicit $n!$ permutation enumeration and exact identity $\mathrm{perm}(A) = |\{\sigma \in S_n : \mathrm{isCycleCover}\,E\,\sigma\}|$.
  - `valiant_xor_gadget_00`, `valiant_xor_gadget_11`, `valiant_xor_gadget_10`, `valiant_xor_gadget_01`, & `valiant_xor_gadget_spec`: Pure kernel verification (`rfl`, **zero axioms**) of all 4 boundary states of Valiant's 4-vertex XOR gadget ($0, 0, 4, 4$).
  - `valiant_counting_reduction`: Exact $\sharp\mathrm{3SAT} \le_p \mathrm{PERM}$ gadget-sum counting identity $\sum w = C \cdot \sharp\mathrm{SAT}$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 8 theorems (all 5 XOR gadget theorems use **zero axioms**; remaining 3 use `[propext, Quot.sound]`).

### 50. Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification
- **Directory:** [`theorems/50-impagliazzo-hardcore-lemma/`](theorems/50-impagliazzo-hardcore-lemma/)
- **Historical Context:** Russell Impagliazzo (FOCS 1995) proved that mild average-case hardness implies the existence of a $\delta$-dense hardcore set on which *f* is almost completely unpredictable, yielding a conceptual proof of Yao's XOR Lemma (1982).
- **Formalized Statements:**
  - `maj_err_implies_corr_nonpos` & `impagliazzo_majority_error_bound`: Any weighted ensemble achieving positive correlation on every $\delta$-dense subset yields a weighted majority circuit erring on $< \delta |X|$ inputs.
  - `impagliazzo_hardcore_lemma` & `impagliazzo_minimax_hardcore_set`: Contrapositive hardcore set existence and minimax extraction of a single $\delta$-dense hardcore set defeating every $C \in \mathcal{C}$.
  - `hardcore_miss_decay`: Exact integer $(1 - \delta)^k$ decay bound on missing *H* across *k* independent samples.
- **Proof Architecture & Axioms:** `hardcore_miss_decay` uses `[propext]`; `maj_err_implies_corr_nonpos` uses `[propext, Quot.sound]`; majority/hardcore theorems use `[propext, Classical.choice, Quot.sound]`.

### 51. The Borodin–Trakhtenbrot Gap Theorem
- **Directory:** [`theorems/51-borodin-trakhtenbrot-gap-theorem/`](theorems/51-borodin-trakhtenbrot-gap-theorem/)
- **Historical Context:** Boris A. Trakhtenbrot (1964) and Allan Borodin (1972) proved that without time-constructibility, arbitrarily huge complexity gaps exist: for any blowup $g(k) \ge k$, some bound $t(n)$ satisfies $\mathbf{DTIME}(t) = \mathbf{DTIME}(g \circ t)$.
- **Formalized Statements:**
  - `gapCand_disjoint`, `pigeonhole_nat`, & `exists_empty_gap_interval`: Disjoint iterated blowup intervals and Pigeonhole proof that at least one of $n + 1$ intervals misses all *n* machines $i < n$.
  - `borodin_trakhtenbrot_gap` & `dtime_gap_collapse`: Computable gap bound `gapTime sys g` proving $\mathbf{DTIME}(\mathrm{gapTime}(g)) = \mathbf{DTIME}(g \circ \mathrm{gapTime}(g))$.
- **Proof Architecture & Axioms:** `gapCand_disjoint` uses `[propext, Quot.sound]`; Pigeonhole and collapse theorems use `[propext, Classical.choice, Quot.sound]`.

### 52. Blum's Speedup Theorem
- **Directory:** [`theorems/52-blum-speedup-theorem/`](theorems/52-blum-speedup-theorem/)
- **Historical Context:** Manuel Blum (JACM 1967, 1995 Turing Award) formulated the machine-independent Blum complexity axioms and proved that for any speedup function *r*, there exists a computable function with no optimal algorithm.
- **Formalized Statements:**
  - `H_speedup_step` & `blum_cancel_at_most_once`: Iterative speedup tower $r(H(r, i+1, n)) < H(r, i, n)$ and unique priority cancellation.
  - `blum_diag_lower_bound` & `blum_speedup_theorem`: Every program *i* computing `blumDiag` exceeds $H(r, i, n)$ a.e. and is beaten by a faster program *j* with $r(\Phi_j(n)) < \Phi_i(n)$ a.e.
- **Proof Architecture & Axioms:** `H_speedup_step` uses `[propext, Quot.sound]`; cancellation and speedup theorems use `[propext, Classical.choice, Quot.sound]`.

### 53. The Razborov–Smolensky Theorem ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for Every Odd Prime *p*)
- **Directory:** [`theorems/53-razborov-smolensky-modq-ac0p/`](theorems/53-razborov-smolensky-modq-ac0p/)
- **Historical Context:** Alexander Razborov (1987) and Roman Smolensky (1987) extended the polynomial method to arbitrary prime fields $\mathbb{F}_p$, separating $\mathrm{MOD}_q$ from $\mathbf{AC}^0[p]$ for distinct primes $p \neq q$.
- **Formalized Statements:**
  - `or_random_subset_nonvanishing`: Over any `OddFinField F`, at least $2^{m - 1}$ random subsets $R \subseteq [m]$ give $\sum_{i \in R} x_i \neq 0$ for any nonzero $x \in \{0, 1\}^m$.
  - `monom_eq_parity_mul_compl`, `evalMPoly_polyMul`, & `smolensky_prime_degree_reduction`: Sign-hypercube complement identity, XOR multilinear multiplication, and $\lfloor n/2 \rfloor + d$ degree collapse over every odd-characteristic field.
- **Proof Architecture & Axioms:** `monom_eq_parity_mul_compl` uses `[propext]`; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 54. The Boppana–Håstad–Zachos Theorem ($\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)
- **Directory:** [`theorems/54-boppana-hastad-zachos-gi-ph/`](theorems/54-boppana-hastad-zachos-gi-ph/)
- **Historical Context:** Ravi Boppana, Johan Håstad, and Stathis Zachos (1987) proved $\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$, showing via $\mathrm{GNI} \in \mathbf{AM}$ (Theorem 33) that Graph Isomorphism is not **NP**-complete unless **PH** collapses (Schöning 1988).
- **Formalized Statements:**
  - `bhz_shared_coin_completeness`, `bhz_shared_coin_soundness`, & `bhz_pi2_to_coam`: Exact integer shared-coin union bound placing $\mathbf{\Pi_2^p} \subseteq \mathbf{coAM}$.
  - `ph_collapse_of_pi2_subset_sigma2`, `boppana_hastad_zachos`, & `gi_not_np_complete_unless_ph_collapses`: Full $\mathbf{PH} = \mathbf{\Sigma_2^p}$ collapse and Graph Isomorphism non-completeness corollary.
- **Proof Architecture & Axioms:** `bhz_shared_coin_soundness` uses `[propext, Quot.sound]`; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 55. Fortnow's Time-Space Lower Bound for SAT (Indirect Diagonalization)
- **Directory:** [`theorems/55-fortnow-time-space-sat/`](theorems/55-fortnow-time-space-sat/)
- **Historical Context:** Lance Fortnow (1997/2000) introduced indirect diagonalization to prove $\mathrm{SAT} \notin \mathbf{DTISP}(n^c, n^d)$ whenever $c(c + d) < 2$, launching time-space lower bounds later sharpened by Ryan Williams (2006/2008).
- **Formalized Statements:**
  - `snapshot_simulation_iff`: Exact $\mathbf{\Sigma_2}$ snapshot alternation trading placing $\mathbf{DTISP}(T, S) \subseteq \mathbf{\Sigma_2 TIME}(b S + T / b)$.
  - `fortnow_exponent_drop`, `fortnow_polylog_space_witness`, `fortnow_sublinear_space_witness`, & `fortnow_time_space_lower_bound`: Exact rational exponent collapse contradicting the Nondeterministic Time Hierarchy whenever $c(c + d) < 2$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 5 theorems (3 exponent theorems use **zero axioms**; simulation and indirect diagonalization use `[propext, Quot.sound]`).

### 56. Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$)
- **Directory:** [`theorems/56-adlemans-theorem-bpp-ppoly/`](theorems/56-adlemans-theorem-bpp-ppoly/)
- **Historical Context:** Leonard M. Adleman (FOCS 1978, 2002 Turing Award) proved $\mathbf{BPP} \subseteq \mathbf{P/poly}$ by amplifying error below $2^{-n}$ and applying a union bound over all $2^n$ inputs to extract a single universal advice string.
- **Formalized Statements:**
  - `sum_weight_allTuples`, `adleman_chernoff_bound`, & `adleman_arith`: Exact integer MGF identity, pure-`Nat` Chernoff bound ($\mathrm{badTuples}(x) \cdot 32^k \le 25^k \cdot m^{2k}$), and $2^n \cdot 25^{3n + 1} < 32^{3n + 1}$.
  - `adlemans_theorem`: Existence of a single fixed advice tuple $r^* \in R^{6n + 2}$ deciding $L(x)$ with zero error on every *x* in a domain of size $\le 2^n$.
- **Proof Architecture & Axioms:** MGF, Chernoff, and arithmetic bounds use `[propext, Quot.sound]`; `adlemans_theorem` uses `[propext, Classical.choice, Quot.sound]`.

### 57. The Aaronson–Wigderson Algebrization Barrier
- **Directory:** [`theorems/57-aaronson-wigderson-algebrization/`](theorems/57-aaronson-wigderson-algebrization/)
- **Historical Context:** Scott Aaronson and Avi Wigderson (STOC 2008 / ACM TOCT 2009) introduced algebrization via multilinear low-degree oracle extensions $\widetilde{A}$, showing that arithmetization techniques still cannot separate **P** from **NP**.
- **Formalized Statements:**
  - `mle_agrees_on_hypercube`, `mle_point_eval`, & `eqPoly_zero_of_mismatch`: Exact Lagrange multilinear low-degree extension over $\mathbb{Z}$, hypercube agreement, and point-oracle Boolean-coordinate vanishing.
  - `algebrizing_collapse_pspace` & `p_ne_np_does_not_algebrize`: Relative to $\widetilde{\mathrm{TQBF}}$, $\mathbf{P}^{\widetilde{A_0}} = \mathbf{NP}^{\widetilde{A_0}} = \mathbf{PSPACE}$, refuting any algebrizing $\mathbf{P} \neq \mathbf{NP}$ separation.
- **Proof Architecture & Axioms:** `algebrizing_collapse_pspace` and `p_ne_np_does_not_algebrize` use **zero axioms**; `eqPoly_zero_of_mismatch` uses `[propext, Quot.sound]`; MLE theorems use `[propext, Classical.choice, Quot.sound]`.

### 58. Dinur's PCP Gap Amplification Theorem
- **Directory:** [`theorems/58-dinur-pcp-gap-amplification/`](theorems/58-dinur-pcp-gap-amplification/)
- **Historical Context:** Irit Dinur (STOC 2006 / JACM 2007, 2019 Gödel Prize) gave a purely combinatorial proof of the PCP Theorem by iterating linear-size gap amplification $O(\log m)$ times to boost UNSAT from $1/m$ to a fixed constant.
- **Formalized Statements:**
  - `unsat_implies_pos_unsatCount` & `dinur_completeness_preserved`: Exact 2-CSP unsatisfiability lower bound ($\ge 1$) and perfect completeness preservation across all rounds.
  - `dinur_round_invariant`, `dinur_log_rounds_constant_gap`, & `dinur_poly_size_bound`: Exact $2^k$ amplification invariant proving $\lfloor \log_2 m \rfloor + 1$ rounds reach constant gap $p / q$ with exact polynomial size $\le 2^c \cdot m^{c + 1}$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 5 theorems (`dinur_completeness_preserved` uses **zero axioms**; remaining 4 use `[propext, Quot.sound]`).

### 59. Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$: Algorithms to Lower Bounds)
- **Directory:** [`theorems/59-williams-nexp-not-in-acc0/`](theorems/59-williams-nexp-not-in-acc0/)
- **Historical Context:** Ryan Williams (STOC 2010 / CCC 2011 / JACM 2014) broke the two-decade $\mathbf{ACC}^0$ lower-bound barrier by proving that any nontrivial $o(2^n)$-time $\mathcal{C}$-SAT algorithm implies $\mathbf{NEXP} \not\subseteq \mathcal{C}$.
- **Formalized Statements:**
  - `succinct_witness_unsat_iff` & `fastSAT_verifies_succinct_witness`: Exact reduction of succinct witness verification to Circuit-UNSAT.
  - `williams_algo_implies_lower_bound`, `williams_nexp_not_in_acc0`, & `williams_savings_beat_overhead`: Speedup budget arithmetic and proof that fast $\mathcal{C}$-SAT implies $\neg(\mathbf{NEXP} \subseteq \mathcal{C})$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 5 theorems (main lower-bound theorems use **zero axioms**; remaining 3 use `[propext]`).

### 60. Raz's Parallel Repetition Framework & Fortnow–Feige–Lovász Counterexample
- **Directory:** [`theorems/60-raz-parallel-repetition-core/`](theorems/60-raz-parallel-repetition-core/)
- **Historical Context:** Fortnow (1989) and Feige (1991) proved that two-prover parallel repetition is non-multiplicative; Ran Raz (STOC 1995 / SIAM J. Comput. 1998) proved that it nevertheless decays exponentially as $(1 - \gamma)^k$.
- **Formalized Statements:**
  - `parRep2_completeness`: Product strategies preserve value 1 under parallel repetition.
  - `ffl_single_game_le_half` & `ffl_parallel_game_eq_half`: Exact Fortnow–Feige–Lovász counterexample proving $\mathrm{val}(G_{\mathrm{FFL}}) \le 1/2$ over all 256 strategies yet $\mathrm{val}(G_{\mathrm{FFL}}^{\otimes 2}) \ge 8/16 = 1/2 > 1/4$.
  - `raz_exponential_decay`: Exact integer exponential decay recurrence `wins k * q^k ≤ (q - p)^k * wins 0`.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`ffl_parallel_game_eq_half` verified by pure kernel `rfl` with **zero axioms**).

### 61. Reingold's Theorem ($\mathrm{USTCON} \in \mathbf{L}$): Rotation Maps & Zig-Zag Product
- **Directory:** [`theorems/61-reingold-ustcon-in-l/`](theorems/61-reingold-ustcon-in-l/)
- **Historical Context:** Reingold, Vadhan, and Wigderson (2000/2002) introduced the zig-zag product $G \text{ ⓩ } H$, and Omer Reingold (STOC 2005 / JACM 2008, 2009 Gödel Prize) iterated graph squaring and zig-zag products to prove $\mathrm{USTCON} \in \mathbf{L}$ ($\mathbf{SL} = \mathbf{L}$).
- **Formalized Statements:**
  - `rotAdj_symm`, `rotSquare_invol`, & `zigZag_invol`: Exact involution symmetry of regular rotation maps, graph squaring $G^2$, and the 3-step RVW zig-zag product $G \text{ ⓩ } H$.
  - `rotSquare_adj_implies_reach`, `zigZag_reach_implies_orig_reach`, `orig_adj_lifts_to_zigZag`, & `reingold_stack_space_linear`: Exact connectivity preservation and $(k + 1) \cdot c = O(\log n)$ recursion stack space.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 7 theorems (`rotAdj_symm` uses **zero axioms**; involution and reachability theorems use `[propext]`).

### 62. Counting Complexity: **#P** Closure, $\mathbf{PP} = \mathbf{coPP}$ & $\mathbf{PP} \subseteq \mathbf{PSPACE}$
- **Directory:** [`theorems/62-toda-valiant-counting-classes/`](theorems/62-toda-valiant-counting-classes/)
- **Historical Context:** John Gill (1977) introduced **PP** and proved $\mathbf{PP} = \mathbf{coPP}$ and $\mathbf{PP} \subseteq \mathbf{PSPACE}$; Leslie Valiant (1979) introduced **#P**.
- **Formalized Statements:**
  - `sharpp_closed_add` & `sharpp_closed_mul`: Exact addition and multiplication closure of **#P** via disjoint-union and Cartesian-product witness spaces.
  - `pp_strict_majority_complement` & `pp_closed_complement`: Tie-free odd-domain padding proving $\mathbf{PP} = \mathbf{coPP}$.
  - `streamingCount_eq_countAcc` & `pp_streaming_decider_correct`: Exact $O(m)$-space streaming witness counter proving $\mathbf{PP} \subseteq \mathbf{PSPACE}$.
- **Proof Architecture & Axioms:** `sharpp_closed_add`, `streamingCount_eq_countAcc`, and `pp_streaming_decider_correct` use `[propext]` only; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 63. Kolmogorov Complexity & the Incompressibility Method
- **Directory:** [`theorems/63-kolmogorov-incompressibility/`](theorems/63-kolmogorov-incompressibility/)
- **Historical Context:** Andrey Kolmogorov (1965), Ray Solomonoff (1964), and Gregory Chaitin (1966) founded algorithmic information theory, powering the Incompressibility Method and the $\Omega(n^2)$ single-tape Turing machine lower bound for PALINDROMES.
- **Formalized Statements:**
  - `kolmogorov_counting_bound` & `exists_incompressible`: At most $2^m - 1$ strings are *m*-compressible under any decompressor *U*, guaranteeing incompressible strings in $\{0, 1\}^n$.
  - `incompressible_image_lower_bound` & `palindrome_time_omega_n_sq`: Injection lower bound and $\Omega(n^2)$ crossing-sequence lower bound across *n* middle cuts.
- **Proof Architecture & Axioms:** Finite surjection counting over `allProgsLt m` and `allVecs n`. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 64. Yao's XOR Lemma (Hardness Amplification from Hardcore Sets)
- **Directory:** [`theorems/64-yaos-xor-lemma/`](theorems/64-yaos-xor-lemma/)
- **Historical Context:** Andrew Chi-Chih Yao (FOCS 1982) stated the XOR Lemma; Goldreich–Nisan–Wigderson (1995) and Impagliazzo (1995) gave full proofs showing $f^{\oplus k}$ amplifies average-case hardness exponentially in *k*.
- **Formalized Statements:**
  - `sumInt_partition` & `xor_advantage_split`: Exact partition of $X^k$ into miss and hit tuples with $|\sum g| \le |\mathrm{Miss}| + |\sum_{\mathrm{Hit}} g|$.
  - `yaos_xor_lemma`: Exact integer bound proving $\mathrm{adv}(C, f^{\oplus k}) \le (1 - p/q)^k + \varepsilon$.
- **Proof Architecture & Axioms:** `allTuples_length` and `sumInt_partition` use `[propext, Quot.sound]`; `xor_advantage_split` and `yaos_xor_lemma` use `[propext, Classical.choice, Quot.sound]`.

### 65. Ambainis's Quantum Adversary Bound
- **Directory:** [`theorems/65-ambainis-quantum-adversary/`](theorems/65-ambainis-quantum-adversary/)
- **Historical Context:** Andris Ambainis (STOC 2000 / JCSS 2002) introduced the Quantum Adversary Method via inner-product progress functions $W(t)$ over hard relations $R \subseteq f^{-1}(1) \times f^{-1}(0)$.
- **Formalized Statements:**
  - `cauchy_schwarz_int` & `ambainis_telescoping_bound`: Exact integer Lagrange Cauchy–Schwarz and $T \cdot \Delta$ progress telescoping bound.
  - `ambainis_adversary_lower_bound` & `quantum_or_adversary_bound`: General $T = \Omega(\sqrt{M})$ adversary bound, instantiated to $n \le 36 T^2$ ($T(\mathrm{OR}_n) = \Omega(\sqrt{n})$).
- **Proof Architecture & Axioms:** Pure `Int`/`Nat` algebra with zero floating point. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 66. Sipser–Spielman Expander Codes (Linear-Time Decoding)
- **Directory:** [`theorems/66-sipser-spielman-expander-codes/`](theorems/66-sipser-spielman-expander-codes/)
- **Historical Context:** Michael Sipser and Daniel A. Spielman (1996) constructed the first asymptotically good linear-time decodable error-correcting codes from $(c, d)$-regular bipartite expander graphs.
- **Formalized Statements:**
  - `unique_neighbor_expansion` & `expander_code_min_distance`: Exact bound $2 |N_S| \le c s + |U|$ guaranteeing unique neighbors and linear minimum distance.
  - `exists_majority_unsat_var`, `flip_strictly_decreases_syndrome`, & `sipser_spielman_decoding`: Majority-unsatisfied variable pigeonhole, strict syndrome decrease, and $O(n)$-step decoding convergence.
- **Proof Architecture & Axioms:** `unique_neighbor_expansion`, `expander_code_min_distance`, `flip_strictly_decreases_syndrome`, and `sipser_spielman_decoding` use `[propext, Quot.sound]`; `exists_majority_unsat_var` uses `[propext, Classical.choice, Quot.sound]`.

### 67. Rice's Theorem (Undecidability of Non-Trivial Semantic Properties)
- **Directory:** [`theorems/67-rices-theorem/`](theorems/67-rices-theorem/)
- **Historical Context:** Henry Gordon Rice (1953) generalized Turing's Halting Theorem by proving that every nontrivial extensional property of partial computable functions is undecidable.
- **Formalized Statements:**
  - `rices_theorem`: Any nontrivial semantic property *P* over a computability model with undecidable halting and effective *s*-*m*-*n* composition (`gate`) is undecidable.
  - `emptiness_undecidable` & `eq_program_undecidable`: Undecidability of language emptiness and semantic program equivalence.
- **Proof Architecture & Axioms:** Halting reduction via `gate c x c₀` / `gate c x c₁` case-splitting on `P M.bot`. Axioms: `[propext, Classical.choice, Quot.sound]`.

### 68. Spira's Formula Depth Balancing Theorem
- **Directory:** [`theorems/68-spira-formula-balancing/`](theorems/68-spira-formula-balancing/)
- **Historical Context:** Philip M. Spira (1971) proved that every Boolean formula of leaf-size *L* can be transformed into an equivalent De Morgan formula of depth $O(\log L)$, showing polynomial-size formulas characterize $\mathbf{NC}^1$.
- **Formalized Statements:**
  - `ctx_eval_mux` & `findSep_bounds`: 1-hole context multiplexer decomposition and heavy-subtree separator guaranteeing $|G| \le \mathrm{limit}$ and $\mathrm{limit} + 1 \le 2|G|$.
  - `spira_depth_balancing`: Every formula of size $\le \mathrm{spiraCap}(k) \approx 2(3/2)^k$ has an equivalent formula of depth $\le 3k + 2$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`[propext]` and `[propext, Quot.sound]`).

### 69. Nisan's Space-Bounded PRG ($\mathbf{BPL} \subseteq \mathbf{DSPACE}(\log^2 n)$)
- **Directory:** [`theorems/69-nisan-space-prg/`](theorems/69-nisan-space-prg/)
- **Historical Context:** Noam Nisan (1990/1992) constructed an explicit $O(\log^2 n)$-seed pseudorandom generator via recursive pairwise-independent hash composition, proving $\mathbf{BPL} \subseteq \mathbf{DSPACE}(\log^2 n)$.
- **Formalized Statements:**
  - `nisanPRG_length` & `nisanPRG_succ`: Recursive generator $G_{k+1}(x, h :: hs) = G_k(x, hs) \mathbin{\Vert} G_k(h(x), hs)$ producing $2^k$ blocks.
  - `nisan_doubling_error`, `nisan_bpl_error_bound`, & `nisanSeedBits_eq`: Exact $(2^k - 1)\delta$ error bound, 1/6 **BPL** error control, and $(k+1)s = O(\log^2 n)$ seed-space bound.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`nisanPRG_succ` uses **zero axioms**; remaining 4 use `[propext, Quot.sound]`).

### 70. Håstad's 3-Bit PCP & Optimal 7/8 Max-3SAT Inapproximability
- **Directory:** [`theorems/70-hastad-3bit-pcp-max3sat/`](theorems/70-hastad-3bit-pcp-max3sat/)
- **Historical Context:** Johan Håstad (STOC 1997 / JACM 2001, 2011 Gödel Prize) used the Long Code 3-bit PCP to prove optimal $7/8 + \varepsilon$ inapproximability for Max-3SAT.
- **Formalized Statements:**
  - `longCode_completeness` & `random_3sat_seven_eighths`: Perfect 3-query parity completeness for Long Code dictators and exact 7/8 satisfiability of every 3-literal clause.
  - `linEq4Clauses_spec`, `total3SATClauses_eq`, & `hastad_max3sat_seven_eighths_gap`: Exact 4-clause 3LIN-to-3SAT gadget and $(4m - \varepsilon)$ vs. $(\frac{7}{8}(4m) + \varepsilon)$ gap.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`random_3sat_seven_eighths` and `linEq4Clauses_spec` use **zero axioms**; remaining 3 use `[propext, Quot.sound]`).

### 71. Kleene's Recursion Theorem (Fixed-Point Theorem, Quines & Rice's Theorem)
- **Directory:** [`theorems/71-kleenes-recursion-theorem/`](theorems/71-kleenes-recursion-theorem/)
- **Historical Context:** Stephen Cole Kleene (1938) proved that every total computable program transformation has a semantic fixed point, yielding constructive quines and a fixed-point proof of Rice's Theorem.
- **Formalized Statements:**
  - `kleene_recursion_theorem`: $\forall f,\; \exists e,\; \varphi_e = \varphi_{f(e)}$ in any model with *s*-*m*-*n* composition and diagonal self-application.
  - `quine_exists` & `rice_via_kleene`: Self-printing program existence and undecidability of nontrivial semantic properties via fixed points.
- **Proof Architecture & Axioms:** **100% constructive**: `kleene_recursion_theorem` and `quine_exists` use **zero axioms**; `rice_via_kleene` uses `[propext]`.

### 72. The Myhill–Nerode Theorem (Exact Characterization of Regular Languages)
- **Directory:** [`theorems/72-myhill-nerode-theorem/`](theorems/72-myhill-nerode-theorem/)
- **Historical Context:** John Myhill (1957) and Anil Nerode (1958) proved that a language is regular iff its Nerode right-congruence has finite index, matching the minimal DFA state count.
- **Formalized Statements:**
  - `myhill_nerode_lower_bound`: Any DFA recognizing *L* has at least as many states as any pairwise Nerode-inequivalent list of words.
  - `nerode_finite_index_implies_dfa` & `anbn_not_regular`: Explicit quotient DFA construction from finite representatives and non-regularity of $\{0^k 1^k\}$.
- **Proof Architecture & Axioms:** Pigeonhole on `Fin n` and inductive quotient transition tracking (`[propext, Classical.choice, Quot.sound]`).

### 73. Stockmeyer's Approximate Counting Theorem
- **Directory:** [`theorems/73-stockmeyer-approximate-counting/`](theorems/73-stockmeyer-approximate-counting/)
- **Historical Context:** Larry J. Stockmeyer (1983/1985) proved $(1 \pm \varepsilon)$ multiplicative approximate counting for **#P** in $\mathbf{BPP}^{\mathbf{NP}}$ via pairwise-independent hashing and Chebyshev's inequality.
- **Formalized Statements:**
  - `stockmeyer_first_moment`, `stockmeyer_second_moment`, & `stockmeyer_variance_identity`: Exact integer first/second moments and $\sum_h (M Z(h) - |S|)^2 = |H| |S| (M - 1)$.
  - `stockmeyer_chebyshev_approx`: At least 3/4 of hashes yield a $(1 \pm 1/k)$ multiplicative estimate when $4 k^2 M \le |S|$.
- **Proof Architecture & Axioms:** First/second moments and variance identity are **100% constructive** (`[propext, Quot.sound]`); `stockmeyer_chebyshev_approx` uses `[propext, Classical.choice, Quot.sound]`.

### 74. Ben-Sasson–Wigderson Resolution Width–Size Tradeoff
- **Directory:** [`theorems/74-resolution-width-size-bsw/`](theorems/74-resolution-width-size-bsw/)
- **Historical Context:** Eli Ben-Sasson and Avi Wigderson (1999/2001) proved $w(F \vdash \bot) \le w(F) + \lceil \log_2 S_{\text{tree}} \rceil$, unifying proof complexity lower bounds under clause width.
- **Formalized Statements:**
  - `ResProof.sound`, `restrictProof_spec`, & `liftProof_spec`: Semantic soundness, proof restriction, and width-preserving lifting.
  - `bsw_treelike_width_size`: Every tree-like refutation of size $< 2^d$ yields a refutation of width $\le F.\mathrm{maxWidth} + d$.
- **Proof Architecture & Axioms:** `ResProof.sound` uses `[propext, Quot.sound]`; restriction, lifting, and BSW use `[propext, Classical.choice, Quot.sound]`.

### 75. Haken's Resolution Lower Bound for the Pigeonhole Principle
- **Directory:** [`theorems/75-haken-php-resolution/`](theorems/75-haken-php-resolution/)
- **Historical Context:** Armin Haken (1985) proved the first exponential Resolution lower bound via critical assignments for $\mathrm{PHP}_n^{n+1}$, distilled into a linear clause-width lower bound.
- **Formalized Statements:**
  - `CritAssign.swap_eval_eq_or_hole` & `clause_width_ge_complement_crit`: Swapping unassigned pigeons forces distinct hole literals, giving $w(C) \ge (n+1) - |\mathrm{crit}(C)|$.
  - `exists_mid_crit` & `haken_php_width_lower_bound`: Tree-splitting lemma and width lower bound $P.\mathrm{width} \ge \lfloor (n+1)/3 \rfloor$ for all $n \ge 2$.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 76. The BBBV Quantum Search Lower Bound ($\Omega(\sqrt{N})$ via Hybrid Argument)
- **Directory:** [`theorems/76-bbbv-quantum-search-lower-bound/`](theorems/76-bbbv-quantum-search-lower-bound/)
- **Historical Context:** Bennett, Bernstein, Brassard, and Vazirani (1997) proved that unstructured quantum search over *N* items requires $\Omega(\sqrt{N})$ queries, matching Grover's algorithm.
- **Formalized Statements:**
  - `cauchy_schwarz_ones` & `bbbv_hybrid_bound`: Exact integer Cauchy–Schwarz and hybrid query sensitivity bound $\mathrm{diff}(x)^2 \le 4T \sum_{t < T} \mathrm{amp}(x, t)^2$.
  - `bbbv_search_lower_bound`: Exact integer bound $N \cdot D \le 4 T^2 W$ implying $T = \Omega(\sqrt{N})$.
- **Proof Architecture & Axioms:** Pure `Int` arithmetic with zero floating point (`[propext, Classical.choice, Quot.sound]`).

### 77. Fagin's Theorem ($\mathbf{NP} = \mathbf{SO}\exists$: Descriptive Complexity)
- **Directory:** [`theorems/77-fagins-theorem-np-so/`](theorems/77-fagins-theorem-np-so/)
- **Historical Context:** Ronald Fagin (1974) founded descriptive complexity by proving that **NP** coincides with properties definable in existential second-order logic ($\mathbf{SO}\exists$).
- **Formalized Statements:**
  - `evalTime_poly_bound` & `so_exists_in_np`: Polynomial-time FO evaluation $\le (3N)^{\mathrm{qdepth}}$ ($\mathbf{SO}\exists \subseteq \mathbf{NP}$).
  - `faginFormula` & `fagin_np_iff_so_exists`: Explicit $\mathbf{SO}\exists$ tableau encoding proving `spec.Accepts inp ↔ (faginFormula spec).eval inp`.
- **Proof Architecture & Axioms:** `evalTime_poly_bound` uses `[propext, Quot.sound]`; `so_exists_in_np` and `fagin_np_iff_so_exists` use `[propext, Classical.choice, Quot.sound]`.

### 78. Ehrenfeucht–Fraïssé Games & $\mathrm{EVEN} \notin \mathbf{FO}$
- **Directory:** [`theorems/78-ehrenfeucht-fraisse-games/`](theorems/78-ehrenfeucht-fraisse-games/)
- **Historical Context:** Roland Fraïssé (1954) and Andrzej Ehrenfeucht (1961) characterized first-order equivalence up to quantifier rank *k* via *k*-round back-and-forth pebble games.
- **Formalized Statements:**
  - `ef_implies_fo_equiv`: EF Soundness Theorem ($\mathrm{EFEquiv}\,A\,B\,k \implies \varphi.\mathrm{eval}\,A = \varphi.\mathrm{eval}\,B$ for $\mathrm{qrank}(\varphi) \le k$).
  - `closeK_implies_efEquiv` & `even_not_fo_definable`: Duplicator winning strategy for $A, B \ge 2^k$ and proof that $\mathrm{EVEN} \notin \mathbf{FO}$.
- **Proof Architecture & Axioms:** Distance-preserving invariant `CloseK` with `bestLeft`/`bestRight` nearest-pebble selection (`[propext, Classical.choice, Quot.sound]`).

### 79. Razborov's Monotone Circuit Lower Bound for CLIQUE
- **Directory:** [`theorems/79-razborov-monotone-clique/`](theorems/79-razborov-monotone-clique/)
- **Historical Context:** Alexander A. Razborov (1985) proved the first super-polynomial monotone circuit lower bound for an explicit **NP**-complete problem (*k*-CLIQUE), later refined by Alon and Boppana (1987) to $n^{\Omega(\sqrt{k})}$.
- **Formalized Statements:**
  - `coloringGraph_no_clique` & `pluckSteps_no_false_neg`: $(k-1)$-colorings contain no *k*-clique and sunflower plucking introduces zero false negatives.
  - `approx_false_neg_implies_trunc`, `approx_false_pos_implies_pluck`, & `razborov_monotone_clique_lower_bound`: One-sided truncation/plucking error decomposition and size lower bound.
- **Proof Architecture & Axioms:** Normalized clique-indicator approximators `ApproxTree` with `PluckSteps` (`[propext, Classical.choice, Quot.sound]`).

### 80. Immerman–Vardi Theorem ($\mathbf{P} = \mathbf{FO}(\mathrm{LFP})$)
- **Directory:** [`theorems/80-immerman-vardi-p-lfp/`](theorems/80-immerman-vardi-p-lfp/)
- **Historical Context:** Neil Immerman (1982/1986) and Moshe Y. Vardi (1982) proved that over finite ordered structures, **P** coincides with first-order logic augmented with least fixed points ($\mathbf{FO}(\mathrm{LFP})$).
- **Formalized Statements:**
  - `evalTime_poly_bound` & `lfp_converges_in_poly_steps`: Polynomial convergence and evaluation of monotone `LFPForm` operators.
  - `immermanVardiLFP_iter_spec` & `immerman_vardi_p_iff_folfp`: Step-by-step TM simulation and $\mathbf{P} = \mathbf{FO}(\mathrm{LFP})$ equivalence.
- **Proof Architecture & Axioms:** `evalTime_poly_bound` and `relWeight_le` use `[propext, Quot.sound]`; convergence and equivalence use `[propext, Classical.choice, Quot.sound]`.

### 81. The Alon–Matias–Szegedy (AMS) $F_2$ Streaming Sketch
- **Directory:** [`theorems/81-ams-f2-streaming-sketch/`](theorems/81-ams-f2-streaming-sketch/)
- **Historical Context:** Alon, Matias, and Szegedy (1996/1999, 2005 Gödel Prize) proved that $F_2 = \sum f_i^2$ can be $(1 \pm \varepsilon)$-approximated in $O(\varepsilon^{-2} \log n)$ space using 4-wise independent random signs.
- **Formalized Statements:**
  - `four_tuple_sum` & `ams_unbiased_expectation`: Exact 4-tuple cancellation and $\sum Z(\sigma)^2 = |H| F_2$.
  - `ams_fourth_moment_bound`, `ams_variance_bound`, & `ams_chebyshev_bound`: $\sum Z(\sigma)^4 \le 3|H|F_2^2$, $\mathrm{Var} \le 2F_2^2$, and Chebyshev concentration.
- **Proof Architecture & Axioms:** Pure `Int` moment expansion (`[propext, Classical.choice, Quot.sound]`).

### 82. VSBR Algebraic Circuit Depth Reduction
- **Directory:** [`theorems/82-vsbr-depth-reduction/`](theorems/82-vsbr-depth-reduction/)
- **Historical Context:** Valiant, Skyum, Berkowitz, and Rackoff (1983) proved that any algebraic circuit of size *s* and formal degree *d* balances to depth $O(\log s \cdot \log d + \log^2 d)$.
- **Formalized Statements:**
  - `vsbr_decomp_eq`: Exact frontier/derivative linearization for every gate with $\deg(v) \le 2m$.
  - `vsbr_depth_bound`: Recursive degree-halving depth bound $(\lfloor \log_2 d \rfloor + 1)(\lfloor \log_2 s \rfloor + 3)$.
- **Proof Architecture & Axioms:** `vsbr_depth_bound` uses `[propext, Quot.sound]`; `vsbr_decomp_eq` uses `[propext, Classical.choice, Quot.sound]`.

### 83. Gödel's First Incompleteness Theorem
- **Directory:** [`theorems/83-godels-first-incompleteness/`](theorems/83-godels-first-incompleteness/)
- **Historical Context:** Kurt Gödel (1931) proved that any consistent, recursively axiomatizable system capable of representing elementary arithmetic is incomplete, later strengthened by J. Barkley Rosser (1936) to require only simple consistency.
- **Formalized Statements:**
  - `diagonal_fixed_point`: Constructive Diagonal / Fixed-Point Lemma yielding *G* with $\vdash G \leftrightarrow \neg \mathrm{Prov}(\ulcorner G \urcorner)$.
  - `godel_first_incompleteness` & `godel_rosser_incompleteness`: Semantic/$\omega$-consistent incompleteness and Rosser's pure-consistency incompleteness.
- **Proof Architecture & Axioms:** **100% constructive**: `diagonal_fixed_point` and `godel_rosser_incompleteness` use **zero axioms**; `godel_first_incompleteness` uses `[propext]`.

### 84. Tarski's Undefinability of Truth
- **Directory:** [`theorems/84-tarskis-undefinability-of-truth/`](theorems/84-tarskis-undefinability-of-truth/)
- **Historical Context:** Alfred Tarski (1936) proved that arithmetical truth cannot be defined within arithmetic itself, establishing the object-language / metalanguage hierarchy.
- **Formalized Statements:**
  - `diagonal_lemma` & `tarski_liar_contradiction`: Diagonal fixed point and Liar paradox refutation.
  - `tarski_undefinability_of_truth` & `tarski_no_self_truth_extension`: No formula in a sufficiently expressive language satisfies Tarski's T-schema for all sentences.
- **Proof Architecture & Axioms:** **100% constructive**: `diagonal_lemma` and `tarski_liar_contradiction` use **zero axioms**; undefinability theorems use `[propext]`.

### 85. Chaitin's Incompleteness Theorem
- **Directory:** [`theorems/85-chaitins-incompleteness-theorem/`](theorems/85-chaitins-incompleteness-theorem/)
- **Historical Context:** Gregory Chaitin (1971/1974) gave an information-theoretic incompleteness theorem via Kolmogorov complexity: no consistent formal system can prove $K(x) > L$ beyond a constant ceiling $L = c_S + O(1)$.
- **Formalized Statements:**
  - `exists_incompressible_above`: Infinitely many strings have $K(x) \ge M$ for every *M*.
  - `chaitin_incompleteness_theorem` & `chaitin_explicit_threshold`: Berry-paradox ceiling and explicit `2 * cS + 16` bound.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]`).

### 86. Post's Arithmetical Hierarchy Theorem
- **Directory:** [`theorems/86-post-arithmetical-hierarchy/`](theorems/86-post-arithmetical-hierarchy/)
- **Historical Context:** Stephen Kleene (1943) and Emil Post (1948) classified arithmetical sets into $\Sigma_k^0$ and $\Pi_k^0$, proving the hierarchy is strict and characterizing $\Sigma_{k+1}^0$ via Turing jumps $\emptyset^{(k)}$.
- **Formalized Statements:**
  - `sigma_pi_duality`, `sigma_subset_next`, & `arithmetical_hierarchy_proper`: Quantifier duality and strict $\Sigma_k^0 \subsetneq \Sigma_{k+1}^0$ separation.
  - `post_sigma_succ_implies_re_jump`: Post's characterization of $\Sigma_{k+1}^0$ as r.e. in $\emptyset^{(k)}$.
- **Proof Architecture & Axioms:** `sigma_subset_next` and `post_sigma_succ_implies_re_jump` use **zero axioms**; duality and separation use `[propext, Classical.choice, Quot.sound]`.

### 87. Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$)
- **Directory:** [`theorems/87-aaronson-pp-postbqp/`](theorems/87-aaronson-pp-postbqp/)
- **Historical Context:** Scott Aaronson (2005) proved that polynomial-time quantum computation with postselection (**PostBQP**) equals **PP**.
- **Formalized Statements:**
  - `postbqp_in_pp`: Sum-of-squares integer gap reduction placing $\mathbf{PostBQP} \subseteq \mathbf{PP}$.
  - `exists_dyadic_scale` & `pp_in_postbqp_amp`: Dyadic postselected amplitude amplification separating $\Delta > 0$ ($\ge 9/10$) from $\Delta < 0$ ($\le 1/10$).
- **Proof Architecture & Axioms:** Pure `Int` arithmetic (`[propext, Classical.choice, Quot.sound]`).

### 88. Nayak's Quantum Random Access Code (QRAC) Lower Bound
- **Directory:** [`theorems/88-nayak-quantum-rac-bound/`](theorems/88-nayak-quantum-rac-bound/)
- **Historical Context:** Ashwin Nayak (1999) proved $m \ge (1 - H_2(p))n$ for $(n, m, p)$-QRACs, ruling out exponential quantum compression.
- **Formalized Statements:**
  - `nayak_qrac_lower_bound` & `nayak_bias_sum_bound`: Holevo–Pinsker sequential information bound and Parseval/Helstrom squared-bias bound.
  - `perfect_qrac_lower_bound`: Exact $p = 1$ dimension bound $n \le m$.
- **Proof Architecture & Axioms:** `nayak_qrac_lower_bound` and `nayak_bias_sum_bound` are constructive (`[propext, Quot.sound]`); `perfect_qrac_lower_bound` uses `[propext, Classical.choice, Quot.sound]`.

### 89. Exponential Quantum Query Separations: Deutsch–Jozsa & Simon's Algorithm
- **Directory:** [`theorems/89-simon-deutsch-jozsa-separations/`](theorems/89-simon-deutsch-jozsa-separations/)
- **Historical Context:** David Deutsch and Richard Jozsa (1992) and Daniel Simon (1994) gave the first exponential quantum-classical query separations.
- **Formalized Statements:**
  - `deutsch_jozsa_quantum_exact` & `deutsch_jozsa_det_lower_bound`: 1-query exact Walsh–Hadamard interference vs. $2^{n-1} + 1$ deterministic lower bound.
  - `simon_quantum_orthogonality` & `simon_classical_lower_bound`: Coset interference orthogonality ($\langle y, s \rangle = 0$) vs. $\binom{q}{2} + 1 < 2^n$ classical collision lower bound.
- **Proof Architecture & Axioms:** `simon_quantum_orthogonality` uses `[propext]`; `deutsch_jozsa_quantum_exact` uses `[propext, Quot.sound]`; classical lower bounds use `[propext, Classical.choice, Quot.sound]`.

### 90. Tseitin Resolution Width Lower Bound
- **Directory:** [`theorems/90-tseitin-resolution-width/`](theorems/90-tseitin-resolution-width/)
- **Historical Context:** Tseitin (1968), Urquhart (1987), and Ben-Sasson–Wigderson (2001) proved linear Resolution width lower bounds for odd-charge XOR formulas on expander graphs.
- **Formalized Statements:**
  - `xor_fold_vertexParity` & `tseitin_unsat`: Mod-2 handshaking cancellation and odd-charge unsatisfiability.
  - `tseitin_proper_subset_sat` & `tseitin_width_lower_bound`: Path-flipping proper-subset satisfiability and BSW medium-measure clause extraction.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 91. Fortune's Theorem (Sparse **coNP**-Hard Sets)
- **Directory:** [`theorems/91-fortunes-theorem-sparse-conp/`](theorems/91-fortunes-theorem-sparse-conp/)
- **Historical Context:** Steven Fortune (1979) proved that if a sparse set is **coNP**-hard under polynomial-time many-one reductions, then $\mathbf{P} = \mathbf{NP}$.
- **Formalized Statements:**
  - `Formula.eval_subst` & `many_distinct_images_implies_sat`: Substitution soundness and sparse-set collision extraction.
  - `fortuneStep_sound` & `fortunes_theorem`: Soundness of self-reducibility tree pruning and polynomial-time SAT decision.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 92. Schöning's Low Hierarchy Theorem
- **Directory:** [`theorems/92-schonings-low-hierarchy/`](theorems/92-schonings-low-hierarchy/)
- **Historical Context:** Uwe Schöning (1983) defined the Low Hierarchy $\mathrm{Low}_k$ inside **NP**, proving $\mathbf{NP} \cap \mathbf{coNP} \subseteq \mathrm{Low}_1$, monotonicity, **PH** collapse from **NP**-complete members, and $\mathbf{NP} \cap \mathbf{P/poly} \subseteq \mathrm{Low}_3$.
- **Formalized Statements:**
  - `np_inter_conp_in_low1`, `low_hierarchy_monotone`, `low_npc_collapses_ph`, & `np_ppoly_in_low3`.
- **Proof Architecture & Axioms:** `np_ppoly_in_low3` uses **zero axioms**; monotonicity/collapse use `[propext]`; `np_inter_conp_in_low1` uses `[propext, Quot.sound]`.

### 93. Grädel's Theorem ($\mathbf{NL} = \mathbf{SO}\text{-Krom}$)
- **Directory:** [`theorems/93-gradels-theorem-nl-so-krom/`](theorems/93-gradels-theorem-nl-so-krom/)
- **Historical Context:** Erich Grädel (1991/1992) proved $\mathbf{NL} = \mathbf{SO}\exists\text{-Krom}$ over finite ordered structures.
- **Formalized Statements:**
  - `so_krom_cycle_implies_unsat` & `so_krom_reduces_to_2sat`: 2-SAT implication-graph reduction ($\mathbf{SO}\exists\text{-Krom} \subseteq \mathbf{NL}$).
  - `nl_nonreach_iff_so_krom`: Exact equivalence between digraph non-reachability and $\mathbf{SO}\exists$-Krom ($\mathbf{NL} \subseteq \mathbf{SO}\exists\text{-Krom}$).
- **Proof Architecture & Axioms:** `so_krom_reduces_to_2sat` uses **zero axioms**; `so_krom_cycle_implies_unsat` uses `[propext]`; `nl_nonreach_iff_so_krom` uses `[propext, Classical.choice, Quot.sound]`.

### 94. The First-Order 0–1 Law on Random Graphs
- **Directory:** [`theorems/94-fo-zero-one-law-random-graphs/`](theorems/94-fo-zero-one-law-random-graphs/)
- **Historical Context:** Glebskii–Kogan–Liogon'kii–Talanov (1969) and Ronald Fagin (1976) proved that every first-order graph sentence holds with asymptotic probability 0 or 1 in $G(n, 1/2)$.
- **Formalized Statements:**
  - `ef_implies_fo_equiv` & `extension_implies_ef_equiv`: EF soundness and extension-axiom winning strategy.
  - `extension_failure_count` & `fo_zero_one_law`: Exact $(2^k - 1)^{n-k}$ failure counting and 0–1 dichotomy.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 95. The Pumping Lemma (Regular & Context-Free) and Ogden's Lemma
- **Directory:** [`theorems/95-pumping-and-ogdens-lemmas/`](theorems/95-pumping-and-ogdens-lemmas/)
- **Historical Context:** Rabin–Scott (1959), Bar-Hillel–Perles–Shamir (1961), and William F. Ogden (1968) established the canonical pumping lemmas for regular and context-free languages.
- **Formalized Statements:**
  - `regular_pumping_lemma`: DFA prefix-state pigeonhole pumping.
  - `cfg_ogden_lemma` & `cfg_pumping_lemma`: Marked-position branch-chain pumping in CNF grammars and its all-marked CFG corollary.
- **Proof Architecture & Axioms:** `regular_pumping_lemma` uses `[propext, Quot.sound]`; `cfg_ogden_lemma` and `cfg_pumping_lemma` use `[propext, Classical.choice, Quot.sound]`.

### 96. The CYK Algorithm and Parikh's Theorem
- **Directory:** [`theorems/96-cyk-and-parikhs-theorem/`](theorems/96-cyk-and-parikhs-theorem/)
- **Historical Context:** Cocke–Younger–Kasami (1965/1967) gave the $O(n^3 |G|)$ DP membership algorithm for CNF grammars; Rohit Parikh (1966) proved that every context-free language has a semilinear Parikh image.
- **Formalized Statements:**
  - `cykTable_iff_derives` & `cyk_decides`: Soundness and completeness of CNF CYK dynamic programming.
  - `parikh_linear_pump_realizable` & `parikh_semilinear_decomp`: Core-tree / pump-cycle decomposition and semilinear Parikh image theorem.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 97. Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$
- **Directory:** [`theorems/97-karp-3sat-3col-hamcycle/`](theorems/97-karp-3sat-3col-hamcycle/)
- **Historical Context:** Richard Karp (1972) and Garey–Johnson–Stockmeyer (1976) established canonical **NP**-completeness reductions from 3SAT to 3-Colorability and Directed Hamiltonian Cycle.
- **Formalized Statements:**
  - `threeSat_iff_threeCol`: Exact bidirectional equivalence between 3SAT and 3-colorability of the $(3 + 2n + 6m)$-vertex OR-gadget graph.
  - `threeSat_hamCycle_tour_complete`: Completeness of the assignment-induced row-and-clause tour in $D_{\mathrm{HAM}}(\varphi)$.
- **Proof Architecture & Axioms:** `threeSat_iff_threeCol` uses `[propext, Quot.sound]`; `threeSat_hamCycle_tour_complete` uses `[propext, Classical.choice, Quot.sound]`.

### 98. Black–White Pebbling Games and Time–Space Tradeoffs
- **Directory:** [`theorems/98-black-white-pebbling-tradeoffs/`](theorems/98-black-white-pebbling-tradeoffs/)
- **Historical Context:** Cook (1974), Paul–Tarjan–Celoni (1977), and Gilbert–Lengauer–Tarjan (1980) established pebbling lower bounds and time–space tradeoffs on DAGs.
- **Formalized Statements:**
  - `allPos_length` & `tree_black_pebble_lower_bound`: $2^{h+1} - 1$ tree size and $h + 1$ simultaneous black pebble lower bound on complete binary trees.
  - `validBlackMove_count_le_succ` & `pebble_time_ge_space`: Single-step pebble bound and time lower bound.
- **Proof Architecture & Axioms:** `allPos_length` and `validBlackMove_count_le_succ` use `[propext, Quot.sound]`; `tree_black_pebble_lower_bound` and `pebble_time_ge_space` use `[propext, Classical.choice, Quot.sound]`.

### 99. Pairwise-Independent Hitting Sets, Chebyshev & **RP** Amplification
- **Directory:** [`theorems/99-pairwise-hitting-chebyshev/`](theorems/99-pairwise-hitting-chebyshev/)
- **Historical Context:** Chor–Goldreich (1989) and Cohen–Wigderson (1989) showed that pairwise-independent samplers amplify **RP** error to $\le 1/k$ using $O(\log M)$ random bits via Chebyshev's inequality.
- **Formalized Statements:**
  - `pairwise_first_moment`, `pairwise_second_moment`, & `pairwise_chebyshev_bound`: Exact integer moments and Chebyshev variance identity.
  - `rp_pairwise_amplification`: $\mathrm{missCount} \cdot k \le |H|$ when $|A| \ge M / 2$.
- **Proof Architecture & Axioms:** Moments and Chebyshev variance use `[propext, Quot.sound]`; `rp_pairwise_amplification` uses `[propext, Classical.choice, Quot.sound]`.

### 100. Gödel's Speedup Theorem
- **Directory:** [`theorems/100-godels-speedup-theorem/`](theorems/100-godels-speedup-theorem/)
- **Historical Context:** Kurt Gödel (1936) proved that passing to a stronger formal system $T'$ yields unboundedly shorter proofs for infinitely many theorems already provable in *T*.
- **Formalized Statements:**
  - `provableWithin_iff_searchWithin`: Bounded proof-search decidability.
  - `godels_speedup_theorem` & `godels_infinite_speedup`: Unbounded and infinitely-often proof-length speedup between $T'$ and *T*.
- **Proof Architecture & Axioms:** `provableWithin_iff_searchWithin` uses `[propext, Quot.sound]`; speedup theorems use `[propext, Classical.choice, Quot.sound]`.

### 101. Schaefer's Dichotomy Theorem
- **Directory:** [`theorems/101-schaefers-dichotomy-theorem/`](theorems/101-schaefers-dichotomy-theorem/)
- **Historical Context:** Thomas J. Schaefer (STOC 1978) classified every Boolean constraint satisfaction problem $\mathrm{CSP}(\Gamma)$ into **P** (six tractable polymorphism classes: 0-valid, 1-valid, Horn, dual-Horn, bijunctive, affine) or **NP**-complete.
- **Formalized Statements:**
  - `zeroValid_sat`, `oneValid_sat`, `horn_list_min_solution`, `bijunctive_maj3_closed`, & `affine_xor3_closed`: Exact closure and tractability invariants for Schaefer's six classes.
  - `oneInThree_not_schaefer`, `clause2_is_bijunctive`, & `parityRel_is_affine`: Separation of 1-in-3 SAT from all six classes and exact classification of 2-SAT and $\mathbb{F}_2$-linear equations.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`zeroValid_sat`, `oneValid_sat`, `bijunctive_maj3_closed`, and `affine_xor3_closed` use **zero axioms**; remaining theorems use `[propext]`).

### 102. Berman–Hartmanis Padding Lemma & Isomorphism Theorem
- **Directory:** [`theorems/102-berman-hartmanis-isomorphism/`](theorems/102-berman-hartmanis-isomorphism/)
- **Historical Context:** Leonard Berman and Juris Hartmanis (1977) proved an effective Cantor–Schröder–Bernstein theorem showing that any two languages reducible to each other via length-increasing invertible polynomial reductions are p-isomorphic.
- **Formalized Statements:**
  - `berman_hartmanis_isomorphism`: Explicit alternating-chain bijection between *A* and *B* preserving membership.
  - `paddable_yields_lenIncInv`: Padding functions upgrade arbitrary reductions to length-increasing invertible reductions.
- **Proof Architecture & Axioms:** `berman_hartmanis_isomorphism` uses `[propext, Quot.sound]`; `paddable_yields_lenIncInv` uses `[propext, Classical.choice, Quot.sound]`.

### 103. Fine-Grained Complexity: $\mathrm{SETH} \implies \mathrm{OVH}$ & Sparsification Core
- **Directory:** [`theorems/103-seth-orthogonal-vectors-sparsification/`](theorems/103-seth-orthogonal-vectors-sparsification/)
- **Historical Context:** Impagliazzo–Paturi–Zane (2001) established the Sparsification Lemma and SETH; Ryan Williams (2005) reduced *k*-SAT to Orthogonal Vectors via split-and-list, proving $\mathrm{SETH} \implies \mathrm{OVH}$.
- **Formalized Statements:**
  - `cnfSat_iff_orthogonal_vectors`, `allAssigns_length`, & `balanced_ov_square_eq_two_pow`: Exact split-and-list reduction from CNF-SAT to OV with $N = 2^{n/2}$.
  - `sunflower_clause_split`: Exact clause-sunflower disjunction step underlying the Sparsification Lemma.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 104. Chandra–Kozen–Stockmeyer Theorem ($\mathbf{AP} = \mathbf{PSPACE}$, $\mathbf{AL} = \mathbf{P}$)
- **Directory:** [`theorems/104-chandra-kozen-stockmeyer-alternation/`](theorems/104-chandra-kozen-stockmeyer-alternation/)
- **Historical Context:** Ashok Chandra, Dexter Kozen, and Larry Stockmeyer (JACM 1981) introduced alternating Turing machines and proved $\mathbf{AP} = \mathbf{PSPACE}$ and $\mathbf{AL} = \mathbf{P}$.
- **Formalized Statements:**
  - `evalAltDFS_iff_altAccepts`: Polynomial-space DFS evaluation of alternating game trees ($\mathbf{AP} \subseteq \mathbf{PSPACE}$).
  - `altMidpointGame_iff_reach`: Alternating midpoint reachability game characterizing Savitch reachability ($\mathbf{PSPACE} \subseteq \mathbf{AP}$).
  - `evalDP_iff_altAccepts`: Bottom-up polynomial-time DP evaluation of polynomial-configuration alternating DAGs ($\mathbf{AL} \subseteq \mathbf{P}$).
- **Proof Architecture & Axioms:** `evalAltDFS_iff_altAccepts` and `evalDP_iff_altAccepts` use `[propext, Quot.sound]`; `altMidpointGame_iff_reach` uses `[propext, Classical.choice, Quot.sound]`.

### 105. Downey–Fellows Parameterized Complexity: $\mathbf{FPT} \iff$ Kernelization & Buss's Kernel
- **Directory:** [`theorems/105-downey-fellows-fpt-kernelization/`](theorems/105-downey-fellows-fpt-kernelization/)
- **Historical Context:** Rod Downey and Michael Fellows (1995) founded parameterized complexity, proving that a decidable parameterized problem is in **FPT** iff it admits a kernelization; Samuel Buss (1993) gave the canonical $O(k^2)$ Vertex Cover kernel.
- **Formalized Statements:**
  - `fpt_implies_kernel` & `kernel_implies_fpt`: Exact bidirectional equivalence between fixed-parameter tractability and kernelization.
  - `buss_high_degree_forced` & `buss_edge_bound`: High-degree vertices ($\deg > k$) must lie in every *k*-vertex cover, bounding residual edges by $k^2$.
- **Proof Architecture & Axioms:** `kernel_implies_fpt` uses **zero axioms**; `fpt_implies_kernel` uses `[propext, Quot.sound]`; Buss kernel bounds use `[propext, Classical.choice, Quot.sound]`.

### 106. Fourier Analysis on the Boolean Cube: Parseval, Plancherel & Total Influence
- **Directory:** [`theorems/106-boolean-fourier-parseval-influence/`](theorems/106-boolean-fourier-parseval-influence/)
- **Historical Context:** Discrete Fourier analysis on $\{-1, 1\}^n$ underpins learning theory, social choice, property testing, and circuit complexity (KKL 1988, O'Donnell).
- **Formalized Statements:**
  - `walsh_orthogonality`, `plancherel_identity`, `parseval_identity`, & `parseval_boolean`: Cleared-denominator integer Walsh orthogonality, Plancherel, and Parseval identities.
  - `coord_influence_fourier` & `total_influence_fourier`: Exact Fourier formulas for coordinate influence $\mathrm{Inf}_i(f)$ and total influence $I(f) = \sum_S |S| \widehat{f}(S)^2$.
- **Proof Architecture & Axioms:** Orthogonality, Plancherel, and Parseval use `[propext, Quot.sound]`; influence identities use `[propext, Classical.choice, Quot.sound]`.

### 107. Low-Degree Fourier Concentration & Junta Characterization
- **Directory:** [`theorems/107-fourier-concentration-junta/`](theorems/107-fourier-concentration-junta/)
- **Historical Context:** Linial–Mansour–Nisan (1993) and Friedgut (1998) linked low total influence to high-degree Fourier tail decay and *k*-junta structure.
- **Formalized Statements:**
  - `markov_high_degree_tail`: Exact integer Markov tail bound $d \cdot \sum_{|S| \ge d} \widehat{f}(S)^2 \le 2^n \cdot I(f)$.
  - `junta_fourier_support` & `junta_supportedMasks_length`: Every *J*-junta has Fourier support contained in $2^J$ (at most $2^{|J|}$ nonzero coefficients).
- **Proof Architecture & Axioms:** `markov_high_degree_tail` and `junta_supportedMasks_length` use `[propext, Quot.sound]`; `junta_fourier_support` uses `[propext, Classical.choice, Quot.sound]`.

### 108. Nisan–Szegedy Query Complexity: Sensitivity, Block Sensitivity & Certificates
- **Directory:** [`theorems/108-nisan-szegedy-degree-block-sensitivity/`](theorems/108-nisan-szegedy-degree-block-sensitivity/)
- **Historical Context:** Noam Nisan (1991) and Nisan–Szegedy (1994) established the core hierarchy of Boolean query complexity measures $s(f) \le \mathrm{bs}(f) \le C(f) \le D(f)$.
- **Formalized Statements:**
  - `sensitivity_le_blockSensitivity`, `blockSensitivity_le_certificate`, `certificate_le_decisionTree`, & `cert_one_zero_conflict`: Complete inequality chain and 0/1-certificate intersection property.
- **Proof Architecture & Axioms:** `certificate_le_decisionTree` uses `[propext, Quot.sound]`; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 109. Nečiporuk's Formula Size Lower Bound
- **Directory:** [`theorems/109-neciporuk-formula-lower-bound/`](theorems/109-neciporuk-formula-lower-bound/)
- **Historical Context:** E. I. Nečiporuk (1966) proved the first $\Omega(n^2 / \log n)$ formula size lower bound over the full binary basis by counting distinct subfunctions induced on disjoint variable blocks.
- **Formalized Statements:**
  - `baseCover_complete` & `baseCover_length_le`: Subtree contraction covering all block-induced subfunctions with at most $2^{2\ell + 1}$ functions.
  - `neciporuk_subfunction_bound` & `neciporuk_block_sum_le_leafSize`: Subfunction-count lower bound and additive summation across disjoint variable blocks.
- **Proof Architecture & Axioms:** `neciporuk_block_sum_le_leafSize` uses `[propext, Quot.sound]`; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 110. Andreev's Formula Shrinkage & Universal Function Framework
- **Directory:** [`theorems/110-andreev-formula-shrinkage/`](theorems/110-andreev-formula-shrinkage/)
- **Historical Context:** Bella Subbotovskaya (1961) introduced random restriction shrinkage, and Alexander Andreev (1987) combined shrinkage with a universal XOR-selector function to push De Morgan formula lower bounds to $\Omega(n^{2.5 - o(1)})$.
- **Formalized Statements:**
  - `restrict_sound` & `restrict_leafSize_le_live`: Soundness and leaf-size shrinkage under partial restrictions.
  - `subbotovskaya_annihilation_and`, `subbotovskaya_annihilation_or`, & `andreev_restriction_recovers_f`: Gate-annihilation shrinkage steps and exact recovery of the truth-table function *f* by restricting Andreev's function.
- **Proof Architecture & Axioms:** `restrict_sound` and annihilation lemmas use `[propext]`; `restrict_leafSize_le_live` uses `[propext, Quot.sound]`; `andreev_restriction_recovers_f` uses `[propext, Classical.choice, Quot.sound]`.

### 111. Set Disjointness Communication Lower Bound ($\mathrm{DISJ}_n$)
- **Directory:** [`theorems/111-disjointness-communication-lower-bound/`](theorems/111-disjointness-communication-lower-bound/)
- **Historical Context:** Set Disjointness ($\mathrm{DISJ}_n$) is the canonical hard problem of communication complexity, with $D(\mathrm{DISJ}_n) \ge n$ via complementary fooling sets and randomized $\Omega(n)$ bounds via the Kalyanasundaram–Schnitger (1992) / Razborov (1992) corruption lemma.
- **Formalized Statements:**
  - `protocol_rectangle`, `disj_fooling_set`, & `disj_det_comm_lower_bound`: Exact $2^n$ fooling set proving $D(\mathrm{DISJ}_n) \ge n$.
  - `corruption_averaging_lemma`: Monochromatic-rectangle corruption averaging core.
- **Proof Architecture & Axioms:** `protocol_rectangle` uses `[propext]`; `disj_fooling_set` uses `[propext, Quot.sound]`; lower-bound and corruption lemmas use `[propext, Classical.choice, Quot.sound]`.

### 112. One-Way Communication Lower Bound for $\mathrm{INDEX}_n$ & Streaming Space Bound
- **Directory:** [`theorems/112-index-one-way-communication-streaming/`](theorems/112-index-one-way-communication-streaming/)
- **Historical Context:** Ablayev (1996) and Kremer–Nisan–Ron (1999) established the $\Omega(n)$ one-way communication lower bound for $\mathrm{INDEX}_n$, the primary reduction engine for streaming space lower bounds.
- **Formalized Statements:**
  - `index_one_way_injective` & `index_one_way_lower_bound`: Any exact one-way protocol for $\mathrm{INDEX}_n$ is injective on $\{0, 1\}^n$, forcing at least $2^n$ messages (*n* bits).
  - `streaming_set_membership_space_bound`: Any exact single-pass streaming algorithm for set membership on $[n]$ requires at least $2^n$ distinct memory states (*n* bits).
- **Proof Architecture & Axioms:** `index_one_way_injective` uses `[Quot.sound]`; lower bounds use `[propext, Classical.choice, Quot.sound]`.

### 113. Aho–Ullman–Yannakakis Theorem ($\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$)
- **Directory:** [`theorems/113-aho-ullman-yannakakis-communication-hierarchy/`](theorems/113-aho-ullman-yannakakis-communication-hierarchy/)
- **Historical Context:** Alfred Aho, Jeffrey Ullman, and Mihalis Yannakakis (STOC 1983) proved that deterministic communication complexity is polynomially bounded by $\log C^1(f) \cdot \log C^0(f)$, establishing $\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$.
- **Formalized Statements:**
  - `disjoint_row_or_col`: Any 1-rectangle and 0-rectangle are either row-disjoint or column-disjoint.
  - `auy_double_counting_halving` & `auy_cover_disjoint_and_exact`: Double-counting halving step guaranteeing a rectangle that halves the opposite cover.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 114. Nisan's Certificate Complexity Bound ($C(f) \le \mathrm{bs}(f) \cdot s(f)$)
- **Directory:** [`theorems/114-sensitivity-block-sensitivity-certificate/`](theorems/114-sensitivity-block-sensitivity-certificate/)
- **Historical Context:** Noam Nisan (1991) proved that certificate complexity is bounded by the product of block sensitivity and sensitivity ($C(f) \le \mathrm{bs}(f) \cdot s(f)$), a cornerstone of the polynomial equivalence of Boolean query measures.
- **Formalized Statements:**
  - `minimal_block_length_le_sensitivity`: Every inclusion-minimal sensitive block has size $\le s(f)$.
  - `maximal_family_is_certificate` & `nisan_cert_le_bs_mul_s`: The union of a maximal disjoint family of minimal sensitive blocks forms a certificate of size $\le \mathrm{bs}(f) \cdot s(f)$.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 115. Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution
- **Directory:** [`theorems/115-feasible-interpolation-resolution/`](theorems/115-feasible-interpolation-resolution/)
- **Historical Context:** Jan Krajíček (1997) and Pavel Pudlák (1997) proved that every Resolution refutation of $A(x, y) \land B(x, z)$ yields a Boolean circuit of size at most the proof size separating $\mathrm{SAT}_y(A(x, y))$ from $\mathrm{SAT}_z(B(x, z))$.
- **Formalized Statements:**
  - `extractInterp_size`, `interp_invariant`, & `feasible_interpolation_resolution`: Constructive gate-by-gate circuit extraction preserving the exact interpolation invariant with size $\le |\pi|$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 116. Polynomial Calculus Degree Lower Bound Framework
- **Directory:** [`theorems/116-polynomial-calculus-degree-lower-bound/`](theorems/116-polynomial-calculus-degree-lower-bound/)
- **Historical Context:** Clegg–Edmonds–Impagliazzo (1996) introduced Polynomial Calculus (PC), and Razborov (1998) established degree lower bounds via *d*-pseudomodel linear functionals.
- **Formalized Statements:**
  - `pc_deriv_deg_le`, `pc_sound`, `pc_degree_lower_bound`, & `pc_no_refutation_below_min_axiom_deg`: Degree tracking, soundness, pseudomodel refutation barrier, and minimum-axiom-degree lower bound.
- **Proof Architecture & Axioms:** **100% constructive**: `pc_deriv_deg_le` uses **zero axioms**; `pc_sound` and `pc_degree_lower_bound` use `[propext]`; `pc_no_refutation_below_min_axiom_deg` uses `[propext, Quot.sound]`.

### 117. The Cook–Reckhow Theorem (Propositional Proof Systems & $\mathbf{NP} = \mathbf{coNP}$)
- **Directory:** [`theorems/117-cook-reckhow-theorem/`](theorems/117-cook-reckhow-theorem/)
- **Historical Context:** Stephen Cook and Robert Reckhow (JSL 1979) founded propositional proof complexity by proving that a polynomially bounded proof system for TAUT exists if and only if $\mathbf{NP} = \mathbf{coNP}$.
- **Formalized Statements:**
  - `polyBound_comp_ge`, `cook_reckhow_taut_iff`, & `cook_reckhow_np_eq_conp`: Exact equivalence between polynomially bounded proof systems, $\mathrm{TAUT} \in \mathbf{NP}$, and $\mathbf{NP} = \mathbf{coNP}$.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`[propext]` and `[propext, Quot.sound]`).

### 118. The Baur–Strassen Theorem (Reverse-Mode AD & Partial Derivatives)
- **Directory:** [`theorems/118-baur-strassen-theorem/`](theorems/118-baur-strassen-theorem/)
- **Historical Context:** Walter Baur and Volker Strassen (1983) proved that computing a polynomial $f(x_1, \dots, x_n)$ and all *n* of its partial derivatives simultaneously takes at most 5 times the arithmetic circuit size of *f* alone — the mathematical foundation of reverse-mode automatic differentiation (backpropagation).
- **Formalized Statements:**
  - `backStep_invariant`, `baur_strassen_correct`, & `baur_strassen_size_bound`: Exact reverse-mode adjoint invariant proving simultaneous recovery of all partial derivatives with $\le 5 |C|$ operations.
- **Proof Architecture & Axioms:** `baur_strassen_size_bound` uses `[propext, Quot.sound]`; adjoint invariant and correctness use `[propext, Classical.choice, Quot.sound]`.

### 119. The Leftover Hash Lemma (Universal Hashing & $L_2$ Extraction)
- **Directory:** [`theorems/119-leftover-hash-lemma/`](theorems/119-leftover-hash-lemma/)
- **Historical Context:** Impagliazzo–Levin–Luby (1989) and Håstad–Impagliazzo–Levin–Luby (1999) proved that universal hash functions act as strong randomness extractors via exact collision-probability and $L_2$-distance bounds.
- **Formalized Statements:**
  - `sum_bucketWeight`, `sum_bucketWeight_sq`, `lhl_collision_bound`, & `lhl_l2_uniformity_bound`: Cleared-denominator collision-probability and $L_2$-uniformity bounds for any universal hash family.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 120. Yao's Next-Bit Test Theorem
- **Directory:** [`theorems/120-yaos-next-bit-test/`](theorems/120-yaos-next-bit-test/)
- **Historical Context:** Andrew C. Yao (FOCS 1982) proved that pseudorandomness is equivalent to next-bit unpredictability via a hybrid telescoping reduction.
- **Formalized Statements:**
  - `pointwise_nextBit_identity`, `hybrid_telescope`, `nextBit_advantage_eq_hybrid_gap`, & `yao_next_bit_theorem`: Exact next-bit predictor advantage equivalence and averaging extraction of a predictable coordinate with advantage $\ge \Delta / n$.
- **Proof Architecture & Axioms:** `hybrid_telescope` uses `[propext, Quot.sound]`; remaining theorems use `[propext, Classical.choice, Quot.sound]`.

### 121. Goldreich–Goldwasser–Micali (GGM) PRF Construction
- **Directory:** [`theorems/121-ggm-prf-construction/`](theorems/121-ggm-prf-construction/)
- **Historical Context:** Goldreich, Goldwasser, and Micali (JACM 1986) constructed a Pseudorandom Function (PRF) family from any length-doubling PRG via a depth-*d* binary tree.
- **Formalized Statements:**
  - `ggm_hybrid_zero`, `ggm_hybrid_full`, `ggm_hybrid_step_prg`, & `ggm_security_reduction`: Exact GGM hybrid endpoint identities, one-step PRG tree expansion, and $1/d$ hybrid telescoping reduction.
- **Proof Architecture & Axioms:** `ggm_hybrid_zero` uses **zero axioms**; `ggm_hybrid_full` and `ggm_hybrid_step_prg` use `[propext]`; `ggm_security_reduction` uses `[propext, Classical.choice, Quot.sound]`.

### 122. PPAD End-of-the-Line & Sperner's Lemma Core
- **Directory:** [`theorems/122-sperner-lemma-ppad/`](theorems/122-sperner-lemma-ppad/)
- **Historical Context:** Emanuel Sperner (1928) proved the combinatorial rainbow-simplex parity lemma underlying Brouwer's Fixed-Point Theorem; Christos Papadimitriou (1994) abstracted this parity principle into **PPAD** and its complete problem End-of-the-Line.
- **Formalized Statements:**
  - `directed_handshaking` & `ppad_end_of_the_line`: Any finite directed graph with an unbalanced vertex $v_0$ has a second unbalanced vertex $v_1 \ne v_0$.
  - `sperner_triangle_door_parity`, `sperner_door_parity`, & `sperner_rainbow_exists`: Exact mod-2 door parity proving rainbow triangle existence whenever boundary $\{0, 1\}$-doors are odd.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 123. Grover's Algorithm: Reflection Dynamics & Zalka Optimality Core
- **Directory:** [`theorems/123-grover-amplitude-recurrence/`](theorems/123-grover-amplitude-recurrence/)
- **Historical Context:** Lov Grover (1996) gave an $O(\sqrt{N})$ quantum search algorithm via alternating reflections; Zalka (1999) and BBBV (1997) proved $\Omega(\sqrt{N})$ optimality via hybrid Cauchy–Schwarz bounds.
- **Formalized Statements:**
  - `oracleRefl_involutive`, `oracleRefl_preserves_norm`, `diffusionOp_involutive`, `diffusionOp_preserves_norm`, & `grover_2d_invariant_subspace`: Exact involution, unitarity, and 2D invariant subspace rotation recurrence over $\mathbb{Z}$.
  - `zalka_cauchy_schwarz` & `grover_sqrt_n_lower_bound`: Discrete Cauchy–Schwarz inequality and $c N \le T^2$ query lower bound.
- **Proof Architecture & Axioms:** Reflection/subspace theorems use `[propext]` / `[propext, Quot.sound]`; Zalka lower bounds use `[propext, Classical.choice, Quot.sound]`.

### 124. Holevo's Capacity Bound Core (Orthogonal State Packing & Unitary Invariance)
- **Directory:** [`theorems/124-holevo-quantum-communication-core/`](theorems/124-holevo-quantum-communication-core/)
- **Historical Context:** Alexander Holevo (1973) proved that *n* qubits (dimension $d = 2^n$) convey at most *n* bits of classical information, and at most *d* mutually orthogonal states fit in a *d*-dimensional Hilbert space.
- **Formalized Statements:**
  - `orthogonal_hsInner_invariant`: Exact unitary/orthogonal invariance of the Hilbert–Schmidt inner product $\mathrm{Tr}((UA)^\top(UB)) = \mathrm{Tr}(A^\top B)$.
  - `bessel_orthogonal_bound` & `holevo_orthogonal_packing_bound`: Cleared-denominator Bessel inequality and $M \le d$ orthogonal state packing bound.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 125. Post's Correspondence Problem ($\mathrm{MPCP} \le_m \mathrm{PCP}$ Reduction)
- **Directory:** [`theorems/125-post-correspondence-problem-undecidable/`](theorems/125-post-correspondence-problem-undecidable/)
- **Historical Context:** Emil Post (1946) introduced Post's Correspondence Problem (PCP) and proved it undecidable; Sipser's star-interleaving construction reduces Modified PCP (MPCP) to PCP.
- **Formalized Statements:**
  - `mpcp_to_pcp_sound`, `pcp_to_mpcp_complete`, & `mpcp_iff_pcp`: Full bidirectional equivalence $\mathrm{HasMPCPMatch}(d_0, D) \iff \mathrm{HasPCPMatch}(\mathrm{mpcpToPcp}(d_0, D))$ using delimiter counting and adjacent-star exclusion.
- **Proof Architecture & Axioms:** `mpcp_to_pcp_sound` uses `[propext, Quot.sound]`; completeness and equivalence use `[propext, Classical.choice, Quot.sound]`.

### 126. Kleene's Theorem (DFA ↔ Regular Expressions ↔ ε-NFA)
- **Directory:** [`theorems/126-kleenes-theorem-dfa-regex/`](theorems/126-kleenes-theorem-dfa-regex/)
- **Historical Context:** Stephen Cole Kleene (1956) established the exact equivalence between finite automata and regular expressions, later paired with Ken Thompson's (1968) linear-size ε-NFA construction.
- **Formalized Statements:**
  - `kleeneRegex_iff` & `kleene_dfa_to_regex`: Exact state-elimination recurrence `R(i, j, k)` proving every DFA language is denoted by a regular expression.
  - `kleene_regex_to_enfa`: Structural Thompson construction proving every regular expression is accepted by an ε-NFA.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 127. Rabin–Scott Powerset Construction & 2ᵏ State Blowup
- **Directory:** [`theorems/127-rabin-scott-powerset-nfa-dfa/`](theorems/127-rabin-scott-powerset-nfa-dfa/)
- **Historical Context:** Michael Rabin and Dana Scott (1959, 1976 Turing Award) proved NFAs and DFAs recognize the same class of languages via the powerset construction; Meyer and Fischer (1971) proved the 2ᵏ state blowup is tight.
- **Formalized Statements:**
  - `rabin_scott_powerset_equiv`: Exact subset-automaton simulation preserving language acceptance.
  - `kthNFA_accepts_iff` & `nfa_to_dfa_exponential_lower_bound`: The (k+1)-state NFA for *k*-th-from-last 1 requires at least 2ᵏ DFA states.
- **Proof Architecture & Axioms:** `rabin_scott_powerset_equiv` uses `[propext, Quot.sound]`; lower-bound theorems use `[propext, Classical.choice, Quot.sound]`.

### 128. Craig's Interpolation Theorem (Propositional Logic)
- **Directory:** [`theorems/128-craigs-interpolation-theorem/`](theorems/128-craigs-interpolation-theorem/)
- **Historical Context:** William Craig (1957) proved that whenever *A* ⊨ *B*, there exists an interpolant *I* using only variables shared by *A* and *B* such that *A* ⊨ *I* and *I* ⊨ *B*.
- **Formalized Statements:**
  - `craig_interpolation_propositional`: Iterative variable-elimination disjunction `A[v := ⊥] ∨ A[v := ⊤]` constructs an explicit propositional interpolant *I* over `vars(A) ∩ vars(B)`.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 129. Linear Speedup & Tape Compression Theorems
- **Directory:** [`theorems/129-linear-speedup-tape-compression/`](theorems/129-linear-speedup-tape-compression/)
- **Historical Context:** Juris Hartmanis and Richard Stearns (1965) proved that constant-factor time and space improvements are always achievable on Turing machines via *m*-cell block encoding.
- **Formalized Statements:**
  - `tape_compression_exact`, `tape_compression_write_commutes`, & `tape_compression_space_bound`: Exact *m*-cell block read/write commutation reducing space to ⌈S/m⌉.
  - `linear_speedup_macro_coverage`, `linear_speedup_time_bound`, & `linear_speedup_full_bound`: Macro-step simulation achieving ⌈T/c⌉ + n + 2 time.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`tape_compression_exact` uses `[propext]`; remaining 5 use `[propext, Quot.sound]`).

### 130. Hopcroft–Paul–Valiant Theorem (DTIME(T) ⊆ DSPACE(T / log T) Pebbling Core)
- **Directory:** [`theorems/130-hopcroft-paul-valiant-pebbling/`](theorems/130-hopcroft-paul-valiant-pebbling/)
- **Historical Context:** John Hopcroft, Wolfgang Paul, and Leslie Valiant (JACM 1977) proved DTIME(T) ⊆ DSPACE(T / log T) by reducing block-segmented computation graphs to DAG pebbling.
- **Formalized Statements:**
  - `hpv_light_segment_exists` & `hpv_external_edge_averaging`: Pigeonhole averaging isolating light DAG segments with bounded external edges.
  - `trivial_pebble_bound` & `hpv_space_time_tradeoff`: Pebbling space-time recurrence yielding sublinear T / log T space.
- **Proof Architecture & Axioms:** `trivial_pebble_bound` and `hpv_space_time_tradeoff` use `[propext, Quot.sound]`; averaging theorems use `[propext, Classical.choice, Quot.sound]`.

### 131. PLS (Polynomial Local Search) & Local Max-Cut Existence
- **Directory:** [`theorems/131-pls-local-search-complexity/`](theorems/131-pls-local-search-complexity/)
- **Historical Context:** Johnson, Papadimitriou, and Yannakakis (1988) defined **PLS** to capture local optimization; Schäffer and Yannakakis (1991) proved Local Max-Cut is **PLS**-complete.
- **Formalized Statements:**
  - `pls_local_optimum_exists` & `pls_reduction_sound`: Well-founded ascent guarantees a local optimum in every finite **PLS** instance, and **PLS** reductions map local optima back to local optima.
  - `local_max_cut_exists`: Every weighted graph admits a locally optimal cut.
- **Proof Architecture & Axioms:** `pls_reduction_sound` uses **zero axioms**; existence theorems use `[propext, Classical.choice, Quot.sound]`.

### 132. Papadimitriou's TFNP Hierarchy (PPA, PPAD ⊆ PPA & PPP)
- **Directory:** [`theorems/132-papadimitriou-tfnp-hierarchy/`](theorems/132-papadimitriou-tfnp-hierarchy/)
- **Historical Context:** Christos Papadimitriou (JCSS 1994) organized total **NP** search problems (**TFNP**) by their combinatorial existence principles: handshaking (**PPA**), directed end-of-the-line (**PPAD**), and pigeonhole (**PPP**).
- **Formalized Statements:**
  - `undirected_handshaking_even` & `ppa_odd_degree_partner`: Handshaking lemma proving every odd-degree vertex has an odd-degree partner.
  - `ppad_subset_ppa` & `ppp_pigeonhole_total`: Degree-forgetting embedding **PPAD** ⊆ **PPA** and totality of **PPP** pigeonhole collisions.
- **Proof Architecture & Axioms:** `undirected_handshaking_even` and `ppad_subset_ppa` use `[propext, Quot.sound]`; partner and pigeonhole theorems use `[propext, Classical.choice, Quot.sound]`.

### 133. Approximation Algorithms & Gap-Producing Reductions
- **Directory:** [`theorems/133-approximation-gap-reductions/`](theorems/133-approximation-gap-reductions/)
- **Historical Context:** Gavril (1974) and Sahni–Gonzalez (1976) gave canonical 2-approximation (Vertex Cover via maximal matchings) and 1/2-approximation (Max-Cut via local improvement) algorithms; Arora–Lund et al. framed hardness of approximation via promise gap reductions.
- **Formalized Statements:**
  - `vertex_cover_two_approx` & `max_cut_half_approx`: Maximal-matching 2-approximation for Vertex Cover and local-optimum 1/2-approximation for Max-Cut.
  - `gap_reduction_decides_promise`: Any (α, β)-gap-producing reduction turns a β/α-approximation algorithm into an exact promise decider.
- **Proof Architecture & Axioms:** `vertex_cover_two_approx` and `gap_reduction_decides_promise` use `[propext, Quot.sound]`; `max_cut_half_approx` uses `[propext, Classical.choice, Quot.sound]`.

### 134. Lupanov's Circuit Upper Bound Framework
- **Directory:** [`theorems/134-lupanov-circuit-upper-bound/`](theorems/134-lupanov-circuit-upper-bound/)
- **Historical Context:** Claude Shannon (1949) proved every *n*-bit Boolean function has circuit size O(2ⁿ), and Oleg Lupanov (1958) sharpened this to the asymptotically optimal (1 + o(1)) 2ⁿ / n via strip-partitioned truth-table sharing.
- **Formalized Statements:**
  - `shannon_circuit_correct` & `shannon_circuit_size_le`: Constructive Shannon cofactor circuit of size ≤ 4 · 2ⁿ.
  - `lupanov_strip_eval_exact` & `lupanov_cost_scaled_bound`: Exact strip-partition evaluation and scaled Lupanov cost bound.
- **Proof Architecture & Axioms:** Shannon circuit and Lupanov cost bound use `[propext, Quot.sound]`; `lupanov_strip_eval_exact` uses `[propext, Classical.choice, Quot.sound]`.

### 135. Bonami–Beckner Hypercontractivity (2,4)-Inequality
- **Directory:** [`theorems/135-bonami-beckner-hypercontractivity/`](theorems/135-bonami-beckner-hypercontractivity/)
- **Historical Context:** Aline Bonami (1970) and William Beckner (1975) proved that the noise operator T_ρ contracts L₄ norms to L₂ norms on the Boolean hypercube, powering KKL, Friedgut's junta theorem, and hardness of approximation.
- **Formalized Statements:**
  - `cubeSum_cauchy_schwarz` & `bonami_beckner_2_4`: Cleared-denominator integer Cauchy–Schwarz and full induction on *n* proving ‖f‖₄⁴ ≤ 9ᵈ ‖f‖₂⁴ for every degree-≤ *d* multilinear polynomial on {-1, 1}ⁿ.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 136. Arrow's Impossibility Theorem & Kalai's Fourier Characterization
- **Directory:** [`theorems/136-arrows-impossibility-fourier/`](theorems/136-arrows-impossibility-fourier/)
- **Historical Context:** Kenneth Arrow (1950, 1972 Nobel Prize) proved that no non-dictatorial ranked voting rule satisfies unanimity and independence of irrelevant alternatives; Gil Kalai (2002) reformulated it via degree-1 Fourier weight on the Boolean cube.
- **Formalized Statements:**
  - `arrow_impossibility_dictator`: Every unanimous, NAE-preserving Boolean aggregation rule *f* : {0, 1}ⁿ → {0, 1} is a dictatorship *f(x) = x_d*.
  - `kalai_dictator_fourier_weight_one`: Every dictator concentrates 100% of its Fourier mass on level 1.
- **Proof Architecture & Axioms:** `kalai_dictator_fourier_weight_one` uses `[propext, Quot.sound]`; `arrow_impossibility_dictator` uses `[propext, Classical.choice, Quot.sound]`.

### 137. Strassen's Matrix Multiplication Algorithm (7 Recursive Products)
- **Directory:** [`theorems/137-strassen-matrix-multiplication/`](theorems/137-strassen-matrix-multiplication/)
- **Historical Context:** Volker Strassen (1969) broke the cubic n³ barrier for matrix multiplication using 7 recursive block products, yielding O(n^log₂7) ≈ O(n^2.807) arithmetic complexity.
- **Formalized Statements:**
  - `strassen2_eq_matMul2`, `strassen_recursive_eq_matMul`, & `strassen_strictly_fewer_muls`: Exact 2×2 identity, recursive 2ᵏ×2ᵏ block-matrix correctness, and strict 7ᵏ < 8ᵏ multiplication savings for all k ≥ 1.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 138. Luby–Rackoff 3-Round Feistel PRP Construction
- **Directory:** [`theorems/138-luby-rackoff-feistel-prp/`](theorems/138-luby-rackoff-feistel-prp/)
- **Historical Context:** Michael Luby and Charles Rackoff (SIAM J. Comput. 1988) proved that a 3-round Feistel network instantiated with pseudorandom functions yields a secure pseudorandom permutation (PRP) up to the birthday bound q² / 2ⁿ.
- **Formalized Statements:**
  - `feistelRound_left_inv` & `feistel3_bijective`: Exact invertibility of every Feistel round and full bijectivity of 3-round Feistel networks.
  - `luby_rackoff_collision_bound`: Exact integer birthday collision bound bounding bad-event probability across *q* queries.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 139. Shamir's Threshold Secret Sharing
- **Directory:** [`theorems/139-shamir-secret-sharing/`](theorems/139-shamir-secret-sharing/)
- **Historical Context:** Adi Shamir (CACM 1979) constructed an information-theoretically secure (*t*, *n*)-threshold secret sharing scheme using degree-(*t*-1) polynomial interpolation over a finite field.
- **Formalized Statements:**
  - `lagrange_interpolates` & `shamir_t_reconstruction`: Exact Lagrange interpolation reconstructing the secret *P*(0) from any *t* distinct shares.
  - `shamir_perfect_secrecy`: Given any *t*-1 shares, every candidate secret *s'* ∈ F corresponds to a unique degree-(*t*-1) polynomial consistent with those shares.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 140. Singleton Bound, Unique Decoding Radius & Reed–Solomon MDS Codes
- **Directory:** [`theorems/140-reed-solomon-singleton-decoding/`](theorems/140-reed-solomon-singleton-decoding/)
- **Historical Context:** Irving Reed and Gustave Solomon (1960) introduced polynomial evaluation codes, and Richard Singleton (1964) proved the universal distance ceiling d ≤ n - k + 1, showing Reed–Solomon codes are Maximum Distance Separable (MDS).
- **Formalized Statements:**
  - `hammingDist_triangle` & `unique_decoding_radius`: Metric triangle inequality and unique decoding within radius ⌊(d-1)/2⌋.
  - `singleton_bound` & `reed_solomon_mds`: Projection-pigeonhole proof of |C| ≤ q^(n-d+1) and exact d = n - k + 1 MDS optimality of Reed–Solomon codes.
- **Proof Architecture & Axioms:** Triangle inequality and unique decoding use `[propext, Quot.sound]`; Singleton and MDS theorems use `[propext, Classical.choice, Quot.sound]`.

### 141. Discrete Cheeger Inequality (Spectral Gap ≤ 2h(G))
- **Directory:** [`theorems/141-discrete-cheeger-inequality/`](theorems/141-discrete-cheeger-inequality/)
- **Historical Context:** Noga Alon and Vitali Milman (1985) and Noga Alon (1986) established the discrete Cheeger inequality linking the Laplacian spectral gap λ₂ of a *d*-regular graph to its edge expansion (Cheeger constant) h(G).
- **Formalized Statements:**
  - `centered_indicator_orthog`, `centered_indicator_norm_sq`, & `centered_indicator_laplacian`: Exact zero-mean indicator orthogonality, squared norm, and Laplacian quadratic form evaluation.
  - `cheeger_easy_direction`: Cleared-denominator Rayleigh-quotient bound proving λ₂ ≤ 2h(G) for every cut *S* with 0 < |S| ≤ n/2.
- **Proof Architecture & Axioms:** Centered indicator identities are constructive (`[propext, Quot.sound]`); `cheeger_easy_direction` uses `[propext, Classical.choice, Quot.sound]`.

### 142. Babai's Round-Collapse Theorem (MA ⊆ AM)
- **Directory:** [`theorems/142-babai-am-round-collapse/`](theorems/142-babai-am-round-collapse/)
- **Historical Context:** László Babai (STOC 1985) and Babai–Moran (1988) introduced Arthur–Merlin games and proved that parallel error amplification followed by a union bound over all Merlin proofs swaps quantifier order, yielding **MA** ⊆ **AM**.
- **Formalized Statements:**
  - `ma_to_am_completeness`, `countTrue_passesAll`, & `babai_ma_to_am_soundness`: Perfect completeness preservation, *k*-fold parallel amplification count, and union-bound soundness across all *W* witness strings.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 143. Misra–Gries Heavy Hitters & Count–Min Streaming Sketch
- **Directory:** [`theorems/143-misra-gries-count-min-streaming/`](theorems/143-misra-gries-count-min-streaming/)
- **Historical Context:** Jayadev Misra and David Gries (1982) gave a deterministic O(*k*)-space streaming algorithm finding all *N/k*-heavy hitters; Graham Cormode and S. Muthukrishnan (2005) introduced the randomized Count–Min Sketch for point-query frequency estimation.
- **Formalized Statements:**
  - `misra_gries_invariant` & `misra_gries_heavy_hitter_found`: Decrement-step accounting invariant proving every item with frequency > N/k remains in the table.
  - `cm_never_underestimates` & `cm_universal_expected_error`: Non-underestimation and universal-hashing expected collision error bound.
- **Proof Architecture & Axioms:** Invariant and Count–Min theorems use `[propext, Quot.sound]`; `misra_gries_heavy_hitter_found` uses `[propext, Classical.choice, Quot.sound]`.

### 144. Lovász Local Lemma & Moser–Tardos Entropy Compression
- **Directory:** [`theorems/144-lovasz-local-lemma-moser-tardos/`](theorems/144-lovasz-local-lemma-moser-tardos/)
- **Historical Context:** Paul Erdős and László Lovász (1975) proved the Lovász Local Lemma guaranteeing simultaneous avoidance of rare, sparsely dependent bad events; Robin Moser and Gábor Tardos (JACM 2010, 2020 Gödel Prize) gave a constructive resampling algorithm analyzed via entropy compression.
- **Formalized Statements:**
  - `symmetric_lll_existence`: Finite-prefix conditional-avoidance induction proving Pr[⋂ ¬Aᵢ] > 0 whenever e · p · (d + 1) ≤ 1 (cleared integer form).
  - `moser_tardos_entropy_compression`: Injective witness-log encoding bound proving resampling traces cannot exceed the state-space capacity.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 145. Lindsey's Lemma & Inner Product (IP₂) Communication Lower Bound
- **Directory:** [`theorems/145-lindsey-lemma-ip-discrepancy/`](theorems/145-lindsey-lemma-ip-discrepancy/)
- **Historical Context:** John H. Lindsey II (1964) bounded submatrix sums of Hadamard matrices by √(|A||B|N), which Chor and Goldreich (1988) used to prove linear communication and discrepancy lower bounds for Inner Product mod 2 (IP₂).
- **Formalized Statements:**
  - `hadamard_orthogonality` & `lindsey_lemma_hadamard`: Exact Walsh–Hadamard orthogonality and cleared-integer Lindsey bound (Σ_{A×B} H)² ≤ |A||B| · 2ⁿ.
  - `ip2_monochromatic_rect_bound` & `ip2_comm_complexity_lower_bound`: Every monochromatic rectangle of IP₂ has size ≤ 2ⁿ, forcing deterministic communication depth ≥ n/2.
- **Proof Architecture & Axioms:** `hadamard_orthogonality` uses `[propext, Quot.sound]`; Lindsey and IP₂ lower bounds use `[propext, Classical.choice, Quot.sound]`.

### 146. Cutting Planes Proof System & Polynomial-Size PHP Refutation
- **Directory:** [`theorems/146-cutting-planes-chvatal-gomory/`](theorems/146-cutting-planes-chvatal-gomory/)
- **Historical Context:** Václav Chvátal (1973) and Ralph Gomory introduced integer-linear cutting-plane rules; Cook, Coullard, and Turán (1987) showed Cutting Planes refutes the Pigeonhole Principle in polynomial size, exponentially separating it from Resolution (Theorem 75).
- **Formalized Statements:**
  - `cp_soundness` & `cp_refutation_implies_unsat`: Semantic soundness of nonnegative linear combinations and Chvátal–Gomory division rounding over {0, 1}ⁿ.
  - `cp_php_poly_refutation`: Explicit linear-size Cutting Planes refutation of PHP_{n}^{n+1} deriving 0 ≥ 1.
- **Proof Architecture & Axioms:** `[propext, Classical.choice, Quot.sound]`.

### 147. Extended Frege Conservativity & Tseitin Circuit Simulation
- **Directory:** [`theorems/147-frege-extended-frege-tseitin/`](theorems/147-frege-extended-frege-tseitin/)
- **Historical Context:** Grigori Tseitin (1968) introduced extension variables abbreviating subformulas, and Cook–Reckhow (1979) formalized Extended Frege (**eF**), which simulates arbitrary Boolean circuits with linear proof overhead.
- **Formalized Statements:**
  - `ef_conservativity` & `ef_soundness_over_frege`: Adding fresh Tseitin definitions *z ↔ ψ* is semantically conservative and sound over Frege derivations.
  - `tseitin_circuit_simulation`: Every *s*-gate Boolean circuit translates into *s* extension definitions uniquely determining every gate wire.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`tseitin_circuit_simulation` uses `[propext]`; conservativity and soundness use `[propext, Quot.sound]`).

### 148. Quantum No-Cloning Theorem & Exact Quantum Teleportation
- **Directory:** [`theorems/148-no-cloning-quantum-teleportation/`](theorems/148-no-cloning-quantum-teleportation/)
- **Historical Context:** Wootters–Zurek (1982) and Dieks (1982) proved that unknown quantum states cannot be copied by any unitary evolution; Bennett, Brassard, Crépeau, Jozsa, Peres, and Wootters (1993) showed an EPR pair plus 2 classical bits teleports an arbitrary qubit state exactly.
- **Formalized Statements:**
  - `inner2Q_tensor`, `no_cloning_theorem`, & `no_cloning_concrete`: Inner-product preservation forces ⟨ψ|φ⟩² = ⟨ψ|φ⟩, ruling out cloning of non-orthogonal states (instantiated on |0⟩ and |+⟩).
  - `quantum_teleportation_exact`: Exact algebraic verification of all 4 Bell-measurement outcomes and Pauli corrections (*I, X, Z, ZX*) recovering (α, β).
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 149. Bell–CHSH Inequality (≤ 2) & Tsirelson's Quantum Bound (≤ 2√2)
- **Directory:** [`theorems/149-chsh-bell-tsirelson-bound/`](theorems/149-chsh-bell-tsirelson-bound/)
- **Historical Context:** Clauser, Horne, Shimony, and Holt (1969) formulated the Bell–CHSH correlation bound ≤ 2 for local hidden-variable theories; Boris Tsirelson (1980) proved the exact quantum ceiling 2√2 via sum-of-squares decomposition.
- **Formalized Statements:**
  - `chsh_deterministic_bound` & `chsh_lhv_bound`: Deterministic ±1 bound |S| ≤ 2 and convex local hidden-variable average bound.
  - `tsirelson_quantum_bound` & `tsirelson_tight_witness`: Exact squared Tsirelson bound S² ≤ 8 (i.e. |S| ≤ 2√2) via Cauchy–Schwarz and tight witness achieving S² = 8.
- **Proof Architecture & Axioms:** `chsh_deterministic_bound` and `tsirelson_tight_witness` use **zero axioms**; `chsh_lhv_bound` and `tsirelson_quantum_bound` use `[propext, Classical.choice, Quot.sound]`.

### 150. Bernstein–Vazirani Quantum Query Separation (1 vs. n Queries)
- **Directory:** [`theorems/150-bernstein-vazirani-separation/`](theorems/150-bernstein-vazirani-separation/)
- **Historical Context:** Ethan Bernstein and Umesh Vazirani (STOC 1993 / SIAM J. Comput. 1997) proved that a quantum computer recovers a hidden bitstring *s* ∈ {0, 1}ⁿ from an inner-product oracle in 1 query via Walsh–Hadamard interference, whereas any classical algorithm requires *n* queries.
- **Formalized Statements:**
  - `bv_quantum_one_query`: Exact Walsh–Hadamard interference yields amplitude 2ⁿ on |s⟩ and 0 on every y ≠ s after a single phase-oracle query.
  - `bv_classical_query_lower_bound`: Any deterministic query tree of depth < *n* produces fewer than 2ⁿ leaves and fails to distinguish all *s* ∈ {0, 1}ⁿ.
- **Proof Architecture & Axioms:** `bv_quantum_one_query` uses `[propext, Quot.sound]`; `bv_classical_query_lower_bound` uses `[propext, Classical.choice, Quot.sound]`.

### 151. Löb's Theorem & Gödel's Second Incompleteness Theorem
- **Directory:** [`theorems/151-lob-godel-second-incompleteness/`](theorems/151-lob-godel-second-incompleteness/)
- **Historical Context:** Kurt Gödel (1931) proved that no consistent system representing arithmetic can prove its own consistency; Martin Löb (1955) generalized this via Hilbert–Bernays–Löb derivability conditions to show that ⊢ (Prov(⌜φ⌝) → φ) implies ⊢ φ.
- **Formalized Statements:**
  - `lob_theorem`, `godel_second_incompleteness`, & `henkin_sentence_provable`: Diagonal fixed-point derivation of Löb's rule, unprovability of Con(T) in consistent systems, and provability of Henkin sentences.
- **Proof Architecture & Axioms:** **100% constructive**: all 3 theorems depend on **zero Lean axioms**.

### 152. Ackermann Function & Primitive Recursive Separation
- **Directory:** [`theorems/152-ackermann-primitive-recursive-separation/`](theorems/152-ackermann-primitive-recursive-separation/)
- **Historical Context:** Wilhelm Ackermann (1928) and Rózsa Péter (1935) constructed a total computable function that grows strictly faster than every primitive recursive function, proving PR ⊊ Total Computable.
- **Formalized Statements:**
  - `ack_strict_mono_right`, `ack_mono_left`, `primRec_dominated`, & `ack_diag_not_primRec`: Structural induction bounding every *k*-ary primitive recursive function by a fixed Ackermann level `ack c`, separating the diagonal `n ↦ ack n n` from PR.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 153. Propositional Compactness & König's Lemma Core
- **Directory:** [`theorems/153-propositional-compactness-konig/`](theorems/153-propositional-compactness-konig/)
- **Historical Context:** Dénes König (1927) proved that every infinite finitely branching tree contains an infinite path; applied to the binary assignment tree, this yields the Propositional Compactness Theorem: a countable formula set is satisfiable iff every finite prefix is satisfiable.
- **Formalized Statements:**
  - `konig_binary_lemma` & `propositional_compactness`: Classical infinite-branch extraction on binary trees and semantic satisfaction of all formulas along the resulting valuation.
- **Proof Architecture & Axioms:** Axioms: `[propext, Classical.choice, Quot.sound]`.

### 154. Translational Lemma & Hierarchy Collapse
- **Directory:** [`theorems/154-translational-lemma-hierarchy-collapse/`](theorems/154-translational-lemma-hierarchy-collapse/)
- **Historical Context:** Padding arguments and the Translational Lemma (Ruby–Fischer 1965, Book 1972) transfer equality upward across complexity classes: if **P** = **NP**, then **E** = **NE** and **EXP** = **NEXP**.
- **Formalized Statements:**
  - `unpadWord_padWord`, `p_eq_np_implies_e_eq_ne`, & `p_eq_np_implies_exp_eq_nexp`: Invertible binary padding transferring deterministic simulations upward to linear-exponential and exponential time.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` (`unpadWord_padWord` uses `[propext]`; collapse theorems use `[propext, Quot.sound]`).

### 155. Book's Tally Language Theorem
- **Directory:** [`theorems/155-books-tally-language-theorem/`](theorems/155-books-tally-language-theorem/)
- **Historical Context:** Ronald V. Book (1974) proved that **E** = **NE** if and only if every tally language in **NP** lies in **P**, linking unary **NP** sets to exponential-time nondeterminism.
- **Formalized Statements:**
  - `tally_subset_ppoly`, `binToNatAux_injective`, `tallyOf_isTally`, & `book_tally_iff_e_eq_ne`: Bijective binary-to-unary encoding and exact bidirectional equivalence between **TALLY** ∩ **NP** ⊆ **P** and **E** = **NE**.
- **Proof Architecture & Axioms:** Encoding/inclusion theorems use `[propext]` / `[propext, Quot.sound]`; `book_tally_iff_e_eq_ne` uses `[propext, Classical.choice, Quot.sound]`.

### 156. Karp's 3-SAT → Subset-Sum → Partition Reductions
- **Directory:** [`theorems/156-karp-subset-sum-partition/`](theorems/156-karp-subset-sum-partition/)
- **Historical Context:** Richard Karp (1972) proved Subset-Sum and Partition **NP**-complete via base-10 carry-free digit gadgets encoding 3-SAT variable assignments and clause slack numbers.
- **Formalized Statements:**
  - `subsetSum_iff_partition` & `sat3_iff_karp_subsetSum`: Exact bidirectional equivalences for Subset-Sum ↔ Partition and Karp's base-10 carry-free 3-SAT → Subset-Sum reduction.
- **Proof Architecture & Axioms:** Axioms: `[propext, Classical.choice, Quot.sound]`.

### 157. Comparison Sorting Lower Bound & Adversary Bound
- **Directory:** [`theorems/157-comparison-sorting-lower-bound/`](theorems/157-comparison-sorting-lower-bound/)
- **Historical Context:** Any comparison-based sorting algorithm must distinguish all *n*! permutations using binary comparisons, forcing height ≥ ⌈log₂(n!)⌉ = Ω(n log n); finding the maximum requires at least *n* − 1 comparisons by an adversary knockout argument.
- **Formalized Statements:**
  - `comparison_sorting_lower_bound`, `half_pow_le_factorial`, & `max_finding_adversary_lower_bound`: Decision-tree leaf bound `n! ≤ 2^h`, elementary `(n/2)^(n/2) ≤ n!` bound, and tournament adversary bound `n - 1`.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 158. Fine-Grained APSP ↔ Min-Plus Product ↔ Negative Triangle Equivalence
- **Directory:** [`theorems/158-apsp-negative-triangle-equivalence/`](theorems/158-apsp-negative-triangle-equivalence/)
- **Historical Context:** Virginia Vassilevska Williams and Ryan Williams (FOCS 2010 / JACM 2018) proved that All-Pairs Shortest Paths (APSP), Min-Plus Matrix Multiplication, and Negative Triangle detection are subcubically equivalent.
- **Formalized Statements:**
  - `minPlusProd_assoc`, `hasNegTriangle_iff_minPlus`, & `minPlusProd_eq_layered_apsp`: Associativity of min-plus tropical product, exact Negative Triangle ↔ Min-Plus diagonal characterization, and 3-layer DAG APSP embedding.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 159. Post's Functional Completeness Theorem & Maximal Clones
- **Directory:** [`theorems/159-posts-functional-completeness/`](theorems/159-posts-functional-completeness/)
- **Historical Context:** Emil Post (1921, 1941) classified all clones of Boolean functions and proved that a gate basis is functionally complete iff it escapes all five maximal clones (T₀, T₁, self-dual, monotone, affine).
- **Formalized Statements:**
  - `post_necessity`, `nand_escapes_all_five`, `nor_escapes_all_five`, `nand_functionally_complete`, & `nor_functionally_complete`: Preservation of all five clones under composition, explicit escape witnesses for NAND and NOR, and constructive completeness of `{NAND}` and `{NOR}`.
- **Proof Architecture & Axioms:** Escape and completeness theorems are constructive (`[propext, Quot.sound]`); `post_necessity` uses `[propext, Classical.choice, Quot.sound]`.

### 160. Minsky–Papert Perceptrons Theorem (Parity PTF Degree ≥ n)
- **Directory:** [`theorems/160-minsky-papert-perceptrons/`](theorems/160-minsky-papert-perceptrons/)
- **Historical Context:** Marvin Minsky and Seymour Papert (1969) proved that single-layer perceptrons cannot compute XOR and that any polynomial threshold function (PTF) sign-representing PARITYₙ requires degree at least *n*.
- **Formalized Statements:**
  - `xor2_not_ltf`, `monoChar_ortho_parity`, & `parity_ptf_degree_lower_bound`: Linear-inequality refutation of XOR₂, orthogonality of degree-< *n* monomials to PARITYₙ over `{-1, 1}ⁿ`, and degree ≥ *n* PTF lower bound.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`[propext, Quot.sound]`).

### 161. Gate-Elimination Circuit Lower Bounds (Schnorr 2n − 2)
- **Directory:** [`theorems/161-gate-elimination-circuit-lower-bound/`](theorems/161-gate-elimination-circuit-lower-bound/)
- **Historical Context:** Claus-Peter Schnorr (1974) introduced gate elimination over the full binary basis B₂, fixing input variables to eliminate ≥ 2 gates per step and proving the 2n − 2 circuit size lower bound.
- **Formalized Statements:**
  - `circuit_input_wires_bound`, `circuit_size_ge_sub_one`, `gate_elimination_induction`, & `schnorr_2n_minus_2_lower_bound`: Wire-counting lower bound, inductive gate-elimination framework, and Schnorr's `2n - 2` bound for 2-eliminable families.
- **Proof Architecture & Axioms:** Base and inductive elimination theorems use `[propext, Quot.sound]`; wire-counting uses `[propext, Classical.choice, Quot.sound]`.

### 162. Ben-Or–Cleve Algebraic Formulas via 3×3 Iterated Matrix Products
- **Directory:** [`theorems/162-ben-or-cleve-algebraic-formulas/`](theorems/162-ben-or-cleve-algebraic-formulas/)
- **Historical Context:** Michael Ben-Or and Richard Cleve (SIAM J. Comput. 1992) proved that any depth-*d* algebraic formula over a ring is computed by a 3×3 iterated matrix product of length ≤ 4ᵈ using elementary-matrix commutators.
- **Formalized Statements:**
  - `commutator_identity`, `ben_or_cleve_correct`, & `ben_or_cleve_length`: Exact 3×3 commutator identity `[E_{12}(a), E_{23}(b)] = E_{13}(ab)` over any commutative ring and inductive formula compilation with length ≤ 4ᵈ.
- **Proof Architecture & Axioms:** `ben_or_cleve_length` uses `[propext, Quot.sound]`; commutator and correctness use `[propext, Classical.choice, Quot.sound]`.

### 163. Hamming Sphere-Packing & Gilbert–Varshamov Coding Bounds
- **Directory:** [`theorems/163-hamming-gilbert-varshamov-bounds/`](theorems/163-hamming-gilbert-varshamov-bounds/)
- **Historical Context:** Richard Hamming (1950) proved the universal sphere-packing upper bound |C| · Vol(n, t) ≤ 2ⁿ for distance-(2t+1) binary codes, while Edgar Gilbert (1952) and Rom Varshamov (1957) proved the greedy existential lower bound |C| · Vol(n, d−1) ≥ 2ⁿ.
- **Formalized Statements:**
  - `hamming_sphere_packing_bound` & `gilbert_varshamov_bound`: Disjoint Hamming-ball packing upper bound and greedy maximal-code covering lower bound over `{0, 1}ⁿ`.
- **Proof Architecture & Axioms:** Axioms: `[propext, Classical.choice, Quot.sound]`.

### 164. Plotkin Bound & Walsh–Hadamard Code Tightness
- **Directory:** [`theorems/164-plotkin-bound-hadamard-codes/`](theorems/164-plotkin-bound-hadamard-codes/)
- **Historical Context:** Morris Plotkin (1960) proved via double-counting pairwise Hamming distances that any binary code of minimum distance *d* with 2d > n has size |C| ≤ ⌊2d / (2d − n)⌋, matched tightly by Walsh–Hadamard codes at d = n/2.
- **Formalized Statements:**
  - `plotkin_double_count`, `plotkin_bound`, & `hadamard_code_exact_distance`: Exact coordinate-column double-counting identity, Plotkin's integer bound `M(M-1)·2d ≤ M²·n`, and exact `2^(k-1)` distance of Walsh–Hadamard codes.
- **Proof Architecture & Axioms:** `hadamard_code_exact_distance` uses `[propext, Quot.sound]`; double-counting and Plotkin bound use `[propext, Classical.choice, Quot.sound]`.

### 165. Johnson–Lindenstrauss Rademacher Moment Core & Concentration
- **Directory:** [`theorems/165-johnson-lindenstrauss-moment-core/`](theorems/165-johnson-lindenstrauss-moment-core/)
- **Historical Context:** The Johnson–Lindenstrauss Lemma (1984) and Achlioptas's Rademacher projection (2003) preserve Euclidean norms via random ±1 linear sketches whose second moment is unbiased and whose fourth moment is bounded by 3‖x‖₂⁴.
- **Formalized Statements:**
  - `rademacher_second_moment`, `rademacher_fourth_moment`, `rademacher_variance_bound`, & `jl_chebyshev_norm_preservation`: Exact integer second/fourth moments over `{-1, 1}ⁿ`, variance bound `Var ≤ 2‖x‖₂⁴`, and Chebyshev norm-preservation tail.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 166. Blum–Micali PRG Length Extension via Hybrid Argument
- **Directory:** [`theorems/166-blum-micali-prg-extension/`](theorems/166-blum-micali-prg-extension/)
- **Historical Context:** Manuel Blum and Silvio Micali (1984) showed that iterating a 1-bit stretching pseudorandom generator *m* times extends it to an *m*-bit PRG with distinguishing advantage amplified by at most a factor of *m*.
- **Formalized Statements:**
  - `hybrid_zero_eq_prg`, `hybrid_m_eq_uniform`, `hybrid_step_eq_onebit_dist`, & `blum_micali_prg_extension`: Hybrid distribution endpoints, one-step distinguisher reduction, and *m*-step hybrid triangle bound.
- **Proof Architecture & Axioms:** Endpoint and step identities use `[propext, Quot.sound]`; `blum_micali_prg_extension` uses `[propext, Classical.choice, Quot.sound]`.

### 167. k-Wise Independent Moment & Tail Bounds (Pairwise & 4-Wise)
- **Directory:** [`theorems/167-kwise-independent-tail-bounds/`](theorems/167-kwise-independent-tail-bounds/)
- **Historical Context:** Limited *k*-wise independence yields polynomial concentration without full independence: pairwise independence suffices for Chebyshev's inequality, while 4-wise independence yields quartic `O(1/t⁴)` tail bounds.
- **Formalized Statements:**
  - `even_moment_markov_tail`, `pairwise_variance_additive`, `pairwise_chebyshev_tail`, `fourwise_fourth_moment_bound`, & `fourwise_quartic_tail`: Integer even-moment Markov inequality, pairwise variance additivity/Chebyshev tail, and 4-wise fourth-moment quartic tail.
- **Proof Architecture & Axioms:** Axioms: `[propext, Classical.choice, Quot.sound]`.

### 168. Schnorr Sigma Protocol (Completeness, Special Soundness & Perfect HVZK)
- **Directory:** [`theorems/168-schnorr-sigma-protocol-hvzk/`](theorems/168-schnorr-sigma-protocol-hvzk/)
- **Historical Context:** Claus-Peter Schnorr (1989, 1991) introduced the canonical 3-move Sigma protocol for discrete logarithms, satisfying completeness, 2-transcript special soundness, and perfect honest-verifier zero-knowledge (HVZK).
- **Formalized Statements:**
  - `schnorr_completeness`, `schnorr_special_soundness`, & `schnorr_hvzk_perfect`: Algebraic verification over prime-order groups, witness extraction from two accepting transcripts with distinct challenges, and exact bijection between real and simulated transcripts.
- **Proof Architecture & Axioms:** `schnorr_completeness` uses `[propext, Quot.sound]`; soundness and perfect HVZK use `[propext, Classical.choice, Quot.sound]`.

### 169. Pointcheval–Stern / Bellare–Neven Forking & Heavy-Row Splitting Lemma
- **Directory:** [`theorems/169-forking-heavy-row-splitting-lemma/`](theorems/169-forking-heavy-row-splitting-lemma/)
- **Historical Context:** The Splitting Lemma and General Forking Lemma (Pointcheval–Stern 1996, Bellare–Neven 2006) prove that rewinding a successful prover or forger on a fresh challenge produces two distinct accepting transcripts with probability ≥ ε² − ε/|H|.
- **Formalized Statements:**
  - `heavy_mass_lower_bound`, `heavy_row_exists`, `cauchy_schwarz_nat`, & `forking_cauchy_schwarz`: Heavy-row mass lower bound, existence of a row with ≥ ε/2 success rate, and exact integer Cauchy–Schwarz forking bound `R·(Σ aᵢ)² ≤ R·Σ aᵢ²`.
- **Proof Architecture & Axioms:** Heavy-row mass and Cauchy–Schwarz use `[propext, Quot.sound]`; existence and forking bound use `[propext, Classical.choice, Quot.sound]`.

### 170. Nullstellensatz Proof System (Soundness & Parity Degree Lower Bound)
- **Directory:** [`theorems/170-nullstellensatz-proof-system/`](theorems/170-nullstellensatz-proof-system/)
- **Historical Context:** Beame et al. (1994/1996) introduced the algebraic Nullstellensatz propositional proof system, where degree-*d* refutations are ruled out by *d*-designs (linear functionals annihilating low-degree axiom multiples while mapping 1 to a nonzero value).
- **Formalized Statements:**
  - `nullstellensatz_soundness`, `nullstellensatz_design_barrier`, & `parity_nullstellensatz_degree_lower_bound`: Semantic soundness, design-functional barrier, and degree lower bound for mod-2 parity constraints.
- **Proof Architecture & Axioms:** `nullstellensatz_design_barrier` uses `[propext, Quot.sound]`; soundness and parity lower bound use `[propext, Classical.choice, Quot.sound]`.

### 171. Sum-of-Squares (Positivstellensatz) Soundness & Pseudo-Expectation Duality Barrier
- **Directory:** [`theorems/171-sum-of-squares-pseudo-expectation/`](theorems/171-sum-of-squares-pseudo-expectation/)
- **Historical Context:** The Sum-of-Squares (SoS) / Positivstellensatz proof system certifies polynomial infeasibility via sums of squares and ideal combinations, with degree lower bounds witnessed by dual degree-*d* pseudo-expectation functionals (Grigoriev 2001).
- **Formalized Statements:**
  - `sos_soundness`, `sos_pseudo_expectation_barrier`, & `parity_sos_degree_lower_bound`: Soundness of SoS refutations, exact pseudo-expectation duality barrier, and SoS degree lower bound for parity.
- **Proof Architecture & Axioms:** Axioms: `[propext, Classical.choice, Quot.sound]`.

### 172. Ehrenfeucht–Fraïssé Games, Hanf Locality & Graph Connectivity ∉ FO
- **Directory:** [`theorems/172-hanf-locality-connectivity-not-fo/`](theorems/172-hanf-locality-connectivity-not-fo/)
- **Historical Context:** William Hanf (1965) and Ronald Fagin (1975) showed that first-order logic on graphs is purely local: Duplicator wins the *k*-round Ehrenfeucht–Fraïssé game between a long cycle C_{2N} and two disjoint cycles C_N ⊔ C_N for N > 2ᵏ, proving Graph Connectivity ∉ **FO**.
- **Formalized Statements:**
  - `ef_game_preserves_fo`, `cycle_is_connected`, `disjoint_cycles_not_connected`, `cycle_ef_duplicator_wins`, & `conn_not_fo_definable`: EF soundness, cycle connectivity vs. two-cycle disconnectivity, explicit distance-preserving Duplicator strategy, and non-definability of Connectivity in **FO**.
- **Proof Architecture & Axioms:** `ef_game_preserves_fo` and `conn_not_fo_definable` use `[propext, Classical.choice, Quot.sound]`; connectivity separation uses `[propext, Quot.sound]`.

### 173. Superdense Coding & Bell-Basis Orthonormality
- **Directory:** [`theorems/173-superdense-coding-bell-basis/`](theorems/173-superdense-coding-bell-basis/)
- **Historical Context:** Charles Bennett and Stephen Wiesner (1992) showed that sharing a single EPR Bell pair allows Alice to transmit 2 classical bits by applying one of four single-qubit Pauli gates (*I, X, Z, ZX*) and sending just 1 qubit to Bob.
- **Formalized Statements:**
  - `bell_basis_orthonormal`, `alice_pauli_produces_bell`, `superdense_coding_exact`, & `bobDecode_scales_inner`: Exact orthogonality of the 4 Bell states, Pauli-to-Bell mapping, exact 2-bit recovery via CNOT + H decoding, and unitary inner-product preservation.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 4 theorems (`[propext, Quot.sound]`).

### 174. Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core
- **Directory:** [`theorems/174-shor-order-finding-factoring-core/`](theorems/174-shor-order-finding-factoring-core/)
- **Historical Context:** Peter Shor (FOCS 1994 / SIAM J. Comput. 1997) reduced integer factoring to multiplicative order finding and solved period finding exponentially faster via Quantum Fourier Transform (QFT) constructive/destructive interference.
- **Formalized Statements:**
  - `shor_nontrivial_factor`, `CommRing.qft_constructive_interference`, & `CommRing.qft_destructive_interference`: Exact factor extraction `1 < gcd(a^(r/2) ± 1, N) < N` for even order *r* with `a^(r/2) ≢ −1 (mod N)`, concrete `N = 15` witness, and exact QFT geometric-series interference.
- **Proof Architecture & Axioms:** **100% constructive**: zero `Classical.choice` across all 3 theorems (`qft_constructive_interference` uses `[propext]`; factoring and destructive interference use `[propext, Quot.sound]`).

### 175. Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n})
- **Directory:** [`theorems/175-gottesman-knill-clifford-simulation/`](theorems/175-gottesman-knill-clifford-simulation/)
- **Historical Context:** Daniel Gottesman (1998) and Scott Aaronson–Daniel Gottesman (2004) proved that quantum circuits composed of Clifford gates (H, S, CNOT) act as symplectic linear transformations over GF(2)^{2n}, enabling polynomial-time classical stabilizer-tableau simulation.
- **Formalized Statements:**
  - `cliffordH_preserves_symp`, `cliffordS_preserves_symp`, `cliffordCNOT_preserves_symp`, `clifford_circuit_preserves_symp`, `clifford_circuit_linear`, `clifford_circuit_invertible`, & `stabilizer_tableau_invariant`: Symplectic inner-product preservation, GF(2)-linearity, invertibility, and commuting-tableau invariance for arbitrary Clifford circuits.
- **Proof Architecture & Axioms:** H, S, linearity, and invertibility use `[propext]` / `[propext, Quot.sound]`; CNOT and circuit tableau invariance use `[propext, Classical.choice, Quot.sound]`.

### 176. Context-Free Languages: Closure Properties & Chomsky Normal Form
- **Directory:** [`theorems/176-cfl-closure-chomsky-normal-form/`](theorems/176-cfl-closure-chomsky-normal-form/)
- **Historical Context:** Noam Chomsky (1959) established the normal-form theory of context-free grammars, showing that CFLs are closed under union, concatenation, and Kleene star and that every nonempty-word CFG admits an equivalent Chomsky Normal Form grammar whose derivations of length-n strings have exact parse-tree size 2n - 1.
- **Formalized Statements:**
  - We formalize context-free grammars and their derivation relations, proving closure of CFLs under union (`cfl_closure_union`), concatenation (`cfl_closure_concat`), and Kleene star (`cfl_closure_star`), together with the exact Chomsky Normal Form derivation-length identity (`cnf_derivation_length_exact`: every CNF derivation of a terminal word of length n >= 1 uses exactly 2n - 1 rule applications).
- **Proof Architecture & Axioms:** Tagged disjoint-union nonterminal renaming separates grammars cleanly for union, concatenation, and star; structural induction on CNF parse trees gives the exact `2 * w.length - 1` rule count. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 177. Pushdown Automata (PDA) ↔ Context-Free Grammar Equivalence Core
- **Directory:** [`theorems/177-pda-cfg-equivalence-core/`](theorems/177-pda-cfg-equivalence-core/)
- **Historical Context:** Noam Chomsky (1962) and R. James Evey (1963) proved that Pushdown Automata accepting by empty stack recognize the exact same class of languages as Context-Free Grammars.
- **Formalized Statements:**
  - We formalize empty-stack Pushdown Automata and the canonical single-state CFG-to-PDA simulation (`cfgToPDA`), proving both soundness (`cfg_to_pda_sound`: every leftmost CFG derivation is simulated by an accepting PDA run) and completeness (`cfg_to_pda_complete`: every accepting PDA run extracts a valid CFG derivation), yielding the exact equivalence `cfg_pda_equivalence`.
- **Proof Architecture & Axioms:** The single-state PDA pushes right-hand sides on nonterminal tops and matches input symbols on terminal tops; mutual induction on derivation steps and stack-emptying runs establishes bidirectional simulation. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 178. Horn-SAT Unit-Propagation Completeness & Minimal Model Characterization
- **Directory:** [`theorems/178-horn-sat-unit-propagation/`](theorems/178-horn-sat-unit-propagation/)
- **Historical Context:** William F. Dowling and Jean H. Gallier (1984) proved that Horn satisfiability is decidable in linear time via forward-chaining unit propagation, which computes the unique componentwise minimal satisfying model whenever the formula is satisfiable.
- **Formalized Statements:**
  - We formalize Horn clauses and monotone forward-chaining unit propagation (`hornClosure`), proving soundness (`horn_propagation_sound`), completeness (`horn_sat_iff_no_contradiction`), and the unique minimal-model theorem (`horn_minimal_model`: every satisfying assignment dominates the propagated model pointwise).
- **Proof Architecture & Axioms:** Monotone fixed-point iteration over Boolean valuations guarantees that every forced positive variable holds in every model, so the closure either satisfies all clauses (and is pointwise minimal) or falsifies a pure-negative clause (certifying UNSAT). **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 179. Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum)
- **Directory:** [`theorems/179-fine-grained-3sum-reductions/`](theorems/179-fine-grained-3sum-reductions/)
- **Historical Context:** Anka Gajentaan and Mark Overmars (1995) introduced 3-SUM-hardness in computational geometry, and Mihai Pătraşcu (STOC 2010) established fine-grained reductions linking 3-SUM, 3-Array 3-SUM, and Target-Sum.
- **Formalized Statements:**
  - We formalize exact integer-arithmetic fine-grained reductions between 3-SUM, 3-Array 3-SUM, and Target-Sum: `threeSum_iff_threeArray` (exact equivalence via disjoint high-order tag offsets), `targetSum_iff_threeArray_zero` (exact shift reduction), and `threeArray_reduction_size` (exact linear instance-size preservation).
- **Proof Architecture & Axioms:** Tagging the three arrays with modularly separated residue offsets (`8*a + 1`, `8*b + 2`, `8*c - 3`) prevents cross-array false positives while preserving linear array size. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 180. Karp's Set Cover, Hitting Set Duality & Exact Cover Reductions
- **Directory:** [`theorems/180-karp-set-cover-hitting-set-x3c/`](theorems/180-karp-set-cover-hitting-set-x3c/)
- **Historical Context:** Richard Karp (1972) established the NP-completeness of Set Cover, Hitting Set, and Exact Cover by 3-Sets (X3C) as foundational combinatorial covering problems.
- **Formalized Statements:**
  - We formalize exact bidirectional reductions connecting hypergraph covering problems: Set Cover ↔ Hitting Set hypergraph transpose duality (`setCover_iff_hittingSet_dual`), Vertex Cover → Set Cover (`vertexCover_iff_setCover`), and Exact Cover by 3-Sets → Set Cover at the tight threshold `k = n/3` (`x3c_iff_setCover_exact`).
- **Proof Architecture & Axioms:** Incidence transposition maps sets to elements and elements to star-sets, while cardinality counting on 3-element subsets forces any `n/3`-set cover of an `n`-element universe to be pairwise disjoint. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 181. Linear Programming Weak Duality & Complementary Slackness
- **Directory:** [`theorems/181-lp-weak-duality-complementary-slackness/`](theorems/181-lp-weak-duality-complementary-slackness/)
- **Historical Context:** John von Neumann (1947) and David Gale, Harold W. Kuhn, and Albert W. Tucker (1951) established linear programming duality and the complementary slackness optimality criteria.
- **Formalized Statements:**
  - We formalize exact integer-valued primal-dual linear programs (`c^T x` subject to `A x <= b, x >= 0` and dual `b^T y` subject to `A^T y >= c, y >= 0`), proving Weak Duality (`lp_weak_duality`: `c^T x <= b^T y`), Zero-Gap Optimality (`lp_zero_gap_optimal`), and the exact Complementary Slackness characterization (`lp_complementary_slackness_iff`).
- **Proof Architecture & Axioms:** Double-summation interchange `y^T (A x) = (A^T y)^T x` expresses the duality gap `b^T y - c^T x` as a sum of nonnegative products `(b_i - (Ax)_i) y_i + ((A^T y)_j - c_j) x_j`, which vanishes iff every term vanishes. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 182. Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core)
- **Directory:** [`theorems/182-max-flow-min-cut-ford-fulkerson/`](theorems/182-max-flow-min-cut-ford-fulkerson/)
- **Historical Context:** Lester R. Ford Jr. and Delbert R. Fulkerson (1956) proved that the maximum s-t flow value in any capacitated network equals the minimum capacity of an s-t cut, characterized by the absence of residual augmenting paths.
- **Formalized Statements:**
  - We formalize capacitated flow networks, valid s-t flows, s-t cuts, and residual graphs, proving the Flow-Cut Conservation Identity (`flow_value_eq_net_cut`), Weak Duality (`flow_le_cut_capacity`), and the Ford–Fulkerson Augmenting-Path Min-Cut Theorem (`no_augmenting_path_implies_max_flow_eq_min_cut`: when `t` is unreachable from `s` in the residual graph, the reachable set `S` is a saturated min-cut with `flowValue = cutCapacity S`).
- **Proof Architecture & Axioms:** Summing flow conservation over any s-t cut `S` cancels internal edges; when `t` is unreachable from `s` in the residual graph, every forward edge across `S` is saturated and every backward edge carries zero flow. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 183. Hall's Marriage Theorem & König's Bipartite Matching–Vertex Cover Duality
- **Directory:** [`theorems/183-hall-marriage-konig-bipartite/`](theorems/183-hall-marriage-konig-bipartite/)
- **Historical Context:** Philip Hall (1935) characterized the existence of left-saturating matchings in bipartite graphs via the neighborhood condition `|N(S)| >= |S|`, and Dénes König (1931) proved that maximum matching size equals minimum vertex cover size in bipartite graphs.
- **Formalized Statements:**
  - We formalize bipartite graphs, matchings, and vertex covers, proving Hall's Necessity (`hall_necessity`), Hall's Marriage Theorem (`hall_marriage_theorem`: `|N(S)| >= |S|` for all subsets `S` implies a left-saturating matching), König Weak Duality (`konig_weak_duality`), and König's Min-Max Theorem (`konig_bipartite_duality`).
- **Proof Architecture & Axioms:** Augmenting-path alternating-tree exploration either extends a matching by one edge or produces a tight subset violating Hall's condition (for Hall) and an exact minimum vertex cover of size `|M|` (for König). Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 184. Monotone Karchmer–Wigderson Games (Monotone Formula Depth = Monotone KW Communication)
- **Directory:** [`theorems/184-monotone-karchmer-wigderson-games/`](theorems/184-monotone-karchmer-wigderson-games/)
- **Historical Context:** Mauricio Karchmer and Avi Wigderson (STOC 1988) proved that the minimum depth of a monotone Boolean formula computing a monotone function `f` equals the deterministic communication complexity of the monotone KW relation `KW_f^+`.
- **Formalized Statements:**
  - We formalize monotone Boolean formulas and deterministic monotone Karchmer–Wigderson communication protocols, proving both directions of the exact depth-communication equivalence: `monotone_formula_to_kw_protocol` (depth-`d` formula yields `d`-round protocol) and `kw_protocol_to_monotone_formula` (`d`-round protocol yields depth-`d` formula), combined in `monotone_karchmer_wigderson_equivalence`.
- **Proof Architecture & Axioms:** Structural induction translates AND/OR gates into Bob/Alice single-bit messages preserving `(f(x)=1, f(y)=0)`, and conversely compiles each protocol node into a monotone AND/OR gate with exact depth preservation. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 185. Constant-Depth Threshold Circuits (TC⁰): Symmetric Functions & PARITY via Majority Gates
- **Directory:** [`theorems/185-tc0-threshold-circuits-symmetric-parity/`](theorems/185-tc0-threshold-circuits-symmetric-parity/)
- **Historical Context:** Ashok K. Chandra, Larry Stockmeyer, and Uzi Vishkin (SIAM J. Comput. 1984) proved that constant-depth polynomial-size threshold circuits (TC⁰) compute all symmetric Boolean functions—including PARITY—separating TC⁰ strictly from AC⁰.
- **Formalized Statements:**
  - We formalize depth-2 linear threshold circuits over `{0, 1}^n`, proving exact indicator construction (`exactWeight_depth2_threshold`), universal symmetric-function simulation (`symmetric_in_depth2_tc0`), and explicit depth-2 polynomial-size threshold circuits for `PARITY_n` (`parity_in_depth2_tc0`).
- **Proof Architecture & Axioms:** Each Hamming weight `k` is isolated by the difference of two threshold gates `[wt(x) >= k]` and `[wt(x) >= k + 1]`; summing over the accepting weight profile yields a depth-2 threshold circuit for every symmetric function. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 186. Alon's Combinatorial Nullstellensatz (Non-Vanishing Theorem on Finite Grids)
- **Directory:** [`theorems/186-alon-combinatorial-nullstellensatz/`](theorems/186-alon-combinatorial-nullstellensatz/)
- **Historical Context:** Noga Alon (1999) proved the Combinatorial Nullstellensatz: if a multivariate polynomial over an integral domain has a nonzero maximal-degree monomial `∏ x_i^{t_i}` and each grid set `S_i` has size `> t_i`, then the polynomial cannot vanish on the entire Cartesian grid `∏ S_i`.
- **Formalized Statements:**
  - We formalize abstract integral domains and sparse multivariate polynomials (`MPoly R n`), proving univariate non-vanishing (`univariate_nonvanishing`: a nonzero degree-`d` polynomial cannot vanish on `d + 1` distinct points) and Alon's full Multivariate Non-Vanishing Theorem (`alon_combinatorial_nullstellensatz`).
- **Proof Architecture & Axioms:** Univariate root factoring over an integral domain bounds the number of roots by the degree; induction on the number of variables `n` decomposes `f` by powers of `x_0`, using the leading coefficient's inductive non-vanishing point to yield a nonzero univariate slice. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 187. Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation
- **Directory:** [`theorems/187-algebraic-branching-programs-valiant/`](theorems/187-algebraic-branching-programs-valiant/)
- **Historical Context:** Leslie G. Valiant (STOC 1979) introduced Algebraic Branching Programs (ABPs) and proved that every algebraic formula of size `s` can be simulated by an ABP with at most `s + 1` vertices via series-parallel composition.
- **Formalized Statements:**
  - We formalize layered/acyclic Algebraic Branching Programs over an arbitrary commutative ring and algebraic formulas, proving series composition (`evalABP_series`), parallel composition (`evalABP_parallel`), exact formula-to-ABP semantic equivalence (`valiant_formula_to_abp_correct`), and the linear vertex bound (`valiant_formula_to_abp_size`).
- **Proof Architecture & Axioms:** Recursively compiling constants/variables into 2-vertex single edges, additions into parallel `s`-`t` merges, and multiplications into series concatenations yields exact path-sum equality with size bounded linearly by formula size. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 188. Hoeffding-Style Integer MGF Concentration for Bounded Independent Sums
- **Directory:** [`theorems/188-hoeffding-integer-mgf-concentration/`](theorems/188-hoeffding-integer-mgf-concentration/)
- **Historical Context:** Wassily Hoeffding (1963) proved exponential concentration bounds for sums of independent bounded random variables via the Cramér–Chernoff moment-generating-function (MGF) method.
- **Formalized Statements:**
  - We formalize exact integer-arithmetic Cramér–Chernoff concentration over finite product spaces: exponential Markov inequality (`exp_markov_bound`), MGF factorization for independent sums (`mgf_independent_product`), exact integer MGF upper bound for symmetric Rademacher variables (`rademacher_mgf_bound`), and the resulting Hoeffding-style exponential tail bound (`hoeffding_rademacher_tail`).
- **Proof Architecture & Axioms:** Replacing real exponentials with exact rational/integer powers `(1 + λ)^k` and `(1 - λ)^k` preserves exact MGF factorization across independent coordinates and yields a clean, zero-dependency exponential tail bound. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 189. Mantel's & Turán's Extremal Graph Theorems
- **Directory:** [`theorems/189-mantel-turan-extremal-graph-theorems/`](theorems/189-mantel-turan-extremal-graph-theorems/)
- **Historical Context:** Willem Mantel (1907) proved that every triangle-free graph on `n` vertices has at most `⌊n²/4⌋` edges, and Pál Turán (1941) generalized this to `K_{r+1}`-free graphs, proving `2r · |E| <= (r - 1) · n²`.
- **Formalized Statements:**
  - We formalize finite simple graphs, triangle-freeness, and `K_{r+1}`-freeness, proving Mantel's Theorem (`mantel_theorem`: `4 * edgeCount <= n * n`) and Turán's Theorem (`turan_theorem`: `2 * r * edgeCount <= (r - 1) * n * n` for every `K_{r+1}`-free graph on `n` vertices).
- **Proof Architecture & Axioms:** Mantel follows directly from summing `deg(u) + deg(v) <= n` over edges via Cauchy–Schwarz; Turán is proved by induction on `r` splitting vertices into the maximum-degree neighborhood `N(v)` (which is `K_r`-free) and its complement. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 190. Ramsey's Theorem & the Erdős–Szekeres Binomial Upper Bound
- **Directory:** [`theorems/190-ramsey-erdos-szekeres-bound/`](theorems/190-ramsey-erdos-szekeres-bound/)
- **Historical Context:** Frank P. Ramsey (1930) proved that every sufficiently large 2-colored complete graph contains a monochromatic clique, and Paul Erdős and George Szekeres (1935) established the explicit binomial upper bound `R(s, t) <= C(s + t - 2, s - 1)`.
- **Formalized Statements:**
  - We formalize 2-edge-colorings of `Fin n`, monochromatic cliques, and binomial coefficients, proving the pigeonhole neighborhood recurrence (`ramsey_recurrence`) and the full Erdős–Szekeres Ramsey Theorem (`ramsey_erdos_szekeres_bound`: every 2-coloring of `Fin (choose (s + t - 2) (s - 1))` contains either a red `s`-clique or a blue `t`-clique).
- **Proof Architecture & Axioms:** Double induction on `s + t` picks a pivot vertex and applies the pigeonhole principle to its red and blue neighborhoods, using Pascal's identity `C(s+t-2, s-1) = C(s+t-3, s-2) + C(s+t-3, s-1)` to recurse on the larger color class. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 191. Carter–Wegman 2-Universal Hashing & Expected Collision Bound
- **Directory:** [`theorems/191-carter-wegman-2universal-hashing/`](theorems/191-carter-wegman-2universal-hashing/)
- **Historical Context:** J. Lawrence Carter and Mark N. Wegman (JCSS 1979) introduced 2-universal hash families and proved that the affine-mod-prime family `h_{a,b}(x) = ((ax + b) mod p) mod m` achieves collision probability `<= 1/m`, yielding low expected collisions and collision-free hashing for `|S|² < m`.
- **Formalized Statements:**
  - We formalize abstract 2-universal hash families and the concrete Carter–Wegman prime family, proving the Expected Collision Bound (`expected_collisions_bound`), the FKS Collision-Free Key Existence Lemma (`exists_injective_hash_when_small`), and 2-universality of `h_{a,b}` (`cw_prime_is_2universal`).
- **Proof Architecture & Axioms:** For distinct `x, y ∈ Fin p`, the map `(a, b) ↦ (ax+b mod p, ay+b mod p)` injects `cwKeys p` into distinct pairs `r != s`, and each fixed `r` has at most `(p - 1) / m` distinct residues `s` with `s ≡ r (mod m)`. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 192. Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding)
- **Directory:** [`theorems/192-pedersen-commitment-hiding-binding/`](theorems/192-pedersen-commitment-hiding-binding/)
- **Historical Context:** Torben Pryds Pedersen (CRYPTO 1991) introduced the homomorphic commitment scheme `Com(m, r) = g^m h^r` over a prime-order cyclic group, simultaneously achieving information-theoretic perfect hiding and computational binding under the Discrete Logarithm assumption.
- **Formalized Statements:**
  - We formalize prime-order cyclic groups and Pedersen commitments, proving Unique Randomness (`pedersen_unique_randomness`), Information-Theoretic Perfect Hiding (`pedersen_perfect_hiding`: every commitment value is hit by exactly one randomness `r` for every message `m`), and Discrete-Log Binding Extraction (`pedersen_binding_extracts_dlog`: any opening collision `(m₁, r₁) != (m₂, r₂)` explicitly extracts `x` with `h = g^x`).
- **Proof Architecture & Axioms:** Invertibility modulo prime `q` yields both the unique randomness `r` for any `(m, C)` (perfect hiding) and the exact discrete logarithm `x = (m₁ - m₂) * (r₂ - r₁)⁻¹ mod q` from any binding collision. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 193. Cramer–Damgård–Schoenmakers (CDS) OR-Composition of Sigma Protocols
- **Directory:** [`theorems/193-cds-sigma-or-composition/`](theorems/193-cds-sigma-or-composition/)
- **Historical Context:** Ronald Cramer, Ivan Damgård, and Berry Schoenmakers (CRYPTO 1994) showed how to compose any two Sigma protocols into a witness-indistinguishable Sigma protocol proving knowledge of a witness to `x₀` OR `x₁` via XOR challenge splitting `e₀ ⊕ e₁ = e`.
- **Formalized Statements:**
  - We formalize abstract Sigma protocols and the CDS OR-composition, proving Left and Right Completeness (`cds_or_completeness_left`, `cds_or_completeness_right`), 2-Transcript Special Soundness (`cds_or_special_soundness`), Honest-Verifier Zero-Knowledge (`cds_or_hvzk_simulator_valid`), and Perfect Witness Indistinguishability (`cds_or_witness_indistinguishability`).
- **Proof Architecture & Axioms:** The real prover simulates the unknown branch with a random challenge `e_{1-b}` and solves the real branch for `e_b = e ⊕ e_{1-b}`; in any two accepting transcripts with `e != e'`, at least one branch has distinct challenges, allowing extraction. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 194. 1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core
- **Directory:** [`theorems/194-oblivious-transfer-yao-garbled-gate/`](theorems/194-oblivious-transfer-yao-garbled-gate/)
- **Historical Context:** Shimon Even, Oded Goldreich, and Abraham Lempel (1985) formalized 1-out-of-2 Oblivious Transfer (OT), and Andrew C. Yao (FOCS 1986) introduced garbled circuits for secure two-party computation.
- **Formalized Statements:**
  - We formalize Diffie–Hellman-style 1-out-of-2 OT over prime-order groups and OTP-encrypted Yao garbled gates, proving OT Correctness (`ot_correctness`), Perfect Receiver Privacy (`ot_receiver_perfect_privacy`), Sender Trapdoor Extraction (`ot_sender_trapdoor_extraction`), Yao Garbled Gate Correctness (`yao_garbled_gate_correct`), and Inactive-Row Perfect Secrecy (`yao_inactive_row_perfect_secrecy`).
- **Proof Architecture & Axioms:** In OT, the receiver blinds `h` by `g^r` on the chosen branch so both `b=0` and `b=1` induce identical uniform distributions; in Yao's gate, XOR masking with independent wire labels decrypts the active row exactly while leaving the three inactive rows perfectly uniform. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 195. Büchi–Elgot–Trakhtenbrot Core (DFA Acceptance Defined in Existential MSO Logic)
- **Directory:** [`theorems/195-buchi-elgot-trakhtenbrot-mso-regular/`](theorems/195-buchi-elgot-trakhtenbrot-mso-regular/)
- **Historical Context:** J. Richard Büchi (1960), Calvin C. Elgot (1961), and Boris A. Trakhtenbrot (1961) independently proved that a language of finite words is regular if and only if it is definable in Monadic Second-Order (MSO) logic.
- **Formalized Statements:**
  - We formalize DFAs, MSO logic over finite word positions, and an explicit syntactic translation `dfaToEMSO`, proving syntactic Existential MSO membership (`dfaToEMSO_is_emso`) and exact semantic equivalence (`buchi_elgot_trakhtenbrot_dfa_to_emso`: `M.accepts w = true <-> evalMSO w fo so (dfaToEMSO M)`).
- **Proof Architecture & Axioms:** The EMSO sentence existentially quantifies `q` monadic state-partition sets `X_0, ..., X_{q-1}` and enforces covering, disjointness, start state at `0`, transition consistency along `y = x + 1`, and acceptance at `|w|`; induction along `0..|w|` proves uniqueness of the run. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 196. Randomized Query Complexity Lower Bound for PARITY (Yao's Minimax Core)
- **Directory:** [`theorems/196-randomized-query-parity-lower-bound/`](theorems/196-randomized-query-parity-lower-bound/)
- **Historical Context:** Andrew C. Yao (FOCS 1977) introduced the minimax principle for randomized complexity, implying that any randomized query algorithm computing `PARITY_n` with error `< 1/2` must make at least `n` queries in the worst case.
- **Formalized Statements:**
  - We formalize Boolean decision trees, `PARITY_n`, and finite randomized query algorithms, proving that every deterministic decision tree of depth `< n` errs on exact half of `{0, 1}^n` (`parity_shallow_tree_half_error`: `2 * errCount = 2^n`) and Yao's Minimax Lower Bound (`yao_minimax_randomized_parity_lower_bound`: every randomized algorithm of depth `< n` has an input with error rate `>= 1/2`).
- **Proof Architecture & Axioms:** Flipping the first unqueried coordinate `freeVar(x)` defines a fixed-point-free involution on `{0, 1}^n` that preserves the tree's output while flipping `PARITY_n`; double-counting across trees and inputs yields Yao's minimax bound. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 197. DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution
- **Directory:** [`theorems/197-dpll-soundness-completeness-resolution/`](theorems/197-dpll-soundness-completeness-resolution/)
- **Historical Context:** Martin Davis, George Logemann, and Donald Loveland (1962) introduced the DPLL backtracking SAT procedure with unit propagation, whose unsatisfiability traces correspond directly to tree-like resolution refutations.
- **Formalized Statements:**
  - We formalize CNF formulas, tree-like resolution derivations, and the DPLL procedure with unit propagation and branching, proving Resolution Soundness (`resTree_sound`), DPLL Soundness (`dpll_sound`), constructive Resolution Refutation Extraction (`dpll_unsat_extracts_resolution`), and full 3-way equivalence (`dpll_complete_iff_sat`: DPLL returns `none` iff `F` is UNSAT iff `F` has a tree-like resolution refutation).
- **Proof Architecture & Axioms:** Lifting resolution trees across variable restrictions turns each unit-propagation step into a resolution with the unit axiom and each branching step into a resolution combining the `v = true` and `v = false` refutations. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

### 198. Clifford+T Gate Algebra over ℤ[√2, i] & Non-Cliffordness of the T Gate
- **Directory:** [`theorems/198-clifford-t-gate-algebra-non-clifford/`](theorems/198-clifford-t-gate-algebra-non-clifford/)
- **Historical Context:** P. Oscar Boykin, Tal Mor, Matthew Pulver, Vwani Roychowdhury, and Farrokh Vatan (FOCS 1999) established the Clifford+T universal gate set over the cyclotomic ring `ℤ[ω]` (`ω = e^{iπ/4}`), where `T` supplies the essential non-Clifford resource beyond Gottesman–Knill.
- **Formalized Statements:**
  - We formalize the exact cyclotomic ring `ℤ[ω]` (`ω^4 = -1`, `i = ω^2`, `√2 = ω - ω^3`) and 2×2 gate matrices, proving `zomega_fundamental_relations`, `pauli_group_algebra`, `clifford_conjugation_closure` (exact conjugation of all Paulis by `S` and scaled Hadamard `H₂`), `t_gate_relations` (`T T† = I`, `T² = S`), and `t_gate_is_not_clifford` (`T X T† != c • P` for all scalars `c ∈ ℤ[ω]` and all Paulis `P ∈ {I, X, Y, Z}`).
- **Proof Architecture & Axioms:** Exact integer arithmetic in `ℤ[ω]` verifies all Pauli and Clifford identities by computation, while comparing the off-diagonal coordinates of `T X T†` against `c • P` yields an integer contradiction for every Pauli `P`. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 199. Quantum Error Correction: 3-Qubit Bit/Phase-Flip Codes & 9-Qubit Shor Code Core
- **Directory:** [`theorems/199-quantum-error-correction-shor-code/`](theorems/199-quantum-error-correction-shor-code/)
- **Historical Context:** Peter W. Shor (Phys. Rev. A 1995) discovered the first quantum error-correcting code, concatenating the 3-qubit bit-flip and 3-qubit phase-flip repetition codes into a 9-qubit code that corrects arbitrary single-qubit Pauli errors (`I, X, Y, Z`).
- **Formalized Statements:**
  - We formalize 3-qubit and 9-qubit quantum state spaces over exact Gaussian integers `ℤ[i]`, proving exact recovery for the 3-qubit bit-flip code (`bitflip_code_corrects_any_single_X`), the 3-qubit phase-flip code (`phaseflip_code_corrects_any_single_Z`), and Shor's 9-qubit concatenated code (`shor_code_corrects_any_single_pauli`: exact restoration of `8 • encodeShor α β`, up to global phase `i` for `Y = i X Z`, for every `E ∈ {I, X, Z, Y}` on every qubit `(b, j) ∈ Fin 3 × Fin 3`).
- **Proof Architecture & Axioms:** Stage 1 applies intra-block bit-flip syndrome recovery across each 3-qubit block, reducing any single-qubit `X`/`Z`/`Y` error to an inter-block phase error on the 3-block logical state, which Stage 2 corrects via Hadamard-conjugated phase-flip recovery. **100% constructive**: zero `Classical.choice` (`[propext, Quot.sound]` or axiom-free).

### 200. Quantum Phase Estimation (QPE) Exact Dyadic Eigenphase Recovery
- **Directory:** [`theorems/200-quantum-phase-estimation-dyadic/`](theorems/200-quantum-phase-estimation-dyadic/)
- **Historical Context:** Alexei Kitaev (1995) and Richard Cleve, Artur Ekert, Chiara Macchiavello, and Michele Mosca (1998) formulated Quantum Phase Estimation (QPE), using controlled-`U^{2^j}` phase kickback and the inverse Quantum Fourier Transform to recover eigenphases with exponentially high precision.
- **Formalized Statements:**
  - We formalize abstract integral domains equipped with a primitive `N`-th root of unity (`PrimitiveRootRing`), proving the discrete geometric sum identity (`geometric_sum_root_of_unity`), QFT unitarity/orthogonality (`qft_unitarity_orthogonality`), exact dyadic eigenphase recovery (`qpe_dyadic_exact_recovery`: amplitude `2^t` at `y = m` and `0` at every `y != m`), and a concrete verified `N = 4` instance over `ℤ[i]` (`gaussIntRoot4`).
- **Proof Architecture & Axioms:** Telescoping `(x - 1) * ∑_{k=0}^{N-1} x^k = x^N - 1 = 0` over an integral domain forces off-diagonal QFT/QPE amplitudes to vanish whenever `ω^{m - y} != 1`, while diagonal terms sum to `N · 1`. Axioms: standard Lean 4 core (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`).

---

## Formalization Roadmap

All **200/200** theorems are formalized as self-contained, zero-dependency Lean 4 modules organized by area:

### Computability, Logic & Formal Languages
- [x] Undecidability of the Halting Problem & Post's Theorem (`01-undecidability-of-halting`)
- [x] Kolmogorov Complexity & the Incompressibility Method (`63-kolmogorov-incompressibility`)
- [x] Rice's Theorem — Undecidability of Non-Trivial Semantic Properties (`67-rices-theorem`)
- [x] Kleene's Recursion Theorem — Fixed-Point Theorem, Quines & Rice's Theorem (`71-kleenes-recursion-theorem`)
- [x] The Myhill–Nerode Theorem — Exact Characterization of Regular Languages (`72-myhill-nerode-theorem`)
- [x] Gödel's First Incompleteness Theorem (`83-godels-first-incompleteness`)
- [x] Tarski's Undefinability of Truth (`84-tarskis-undefinability-of-truth`)
- [x] Chaitin's Incompleteness Theorem (`85-chaitins-incompleteness-theorem`)
- [x] Post's Arithmetical Hierarchy Theorem (`86-post-arithmetical-hierarchy`)
- [x] The Pumping Lemma (Regular & CFG) and Ogden's Lemma (`95-pumping-and-ogdens-lemmas`)
- [x] The CYK Algorithm and Parikh's Theorem (`96-cyk-and-parikhs-theorem`)
- [x] Gödel's Speedup Theorem (`100-godels-speedup-theorem`)
- [x] Post's Correspondence Problem ($\mathrm{MPCP} \le_m \mathrm{PCP}$ Reduction) (`125-post-correspondence-problem-undecidable`)
- [x] Kleene's Theorem (DFA ↔ Regular Expressions ↔ ε-NFA) (`126-kleenes-theorem-dfa-regex`)
- [x] Rabin–Scott Powerset Construction & 2ᵏ State Blowup (`127-rabin-scott-powerset-nfa-dfa`)
- [x] Craig's Interpolation Theorem (Propositional Logic) (`128-craigs-interpolation-theorem`)
- [x] Löb's Theorem & Gödel's Second Incompleteness Theorem (`151-lob-godel-second-incompleteness`)
- [x] Ackermann Function & Primitive Recursive Separation (`152-ackermann-primitive-recursive-separation`)
- [x] Propositional Compactness & König's Lemma Core (`153-propositional-compactness-konig`)
- [x] Context-Free Languages: Closure Properties & Chomsky Normal Form (`176-cfl-closure-chomsky-normal-form`)
- [x] Pushdown Automata (PDA) ↔ Context-Free Grammar Equivalence Core (`177-pda-cfg-equivalence-core`)
- [x] Horn-SAT Unit-Propagation Completeness & Minimal Model Characterization (`178-horn-sat-unit-propagation`)

### Time, Space, Hierarchies & Structural Complexity
- [x] 2-SAT Implication Graph Characterization (`02-2sat-implication-graph`)
- [x] Vertex Cover–Independent Set Duality & $\mathrm{SAT} \le_p \mathrm{INDSET} / \mathrm{VERTEXCOVER}$ (`03-sat-indset-vertexcover-reductions`)
- [x] Savitch's Midpoint Reachability & $\mathbf{PSPACE} = \mathbf{NPSPACE}$ (`04-savitch-midpoint-reachability`)
- [x] Deterministic Time Hierarchy Theorem ($\mathbf{DTIME}(f) \subsetneq \mathbf{DTIME}(g)$, $\mathbf{P} \subsetneq \mathbf{EXP}$) (`07-time-hierarchy-theorem`)
- [x] Space Hierarchy Theorem ($\mathbf{DSPACE}(f) \subsetneq \mathbf{DSPACE}(g)$, $\mathbf{L} \subsetneq \mathbf{PSPACE}$) (`08-space-hierarchy-theorem`)
- [x] Ladner's Theorem ($\mathbf{P} \neq \mathbf{NP} \implies \mathbf{NPI} \neq \emptyset$ via delayed diagonalization) (`09-ladners-theorem`)
- [x] Immerman–Szelepcsényi Theorem ($\mathbf{NL} = \mathbf{coNL}$ via inductive counting) (`10-immerman-szelepcsenyi-nl-conl`)
- [x] Baker–Gill–Solovay Theorem (**P** vs. **NP** relative to oracles) (`14-baker-gill-solovay-oracles`)
- [x] **P/poly** equals polynomial-time Turing reducibility to sparse sets (`16-p-poly-eq-p-sparse`)
- [x] Mahaney's Theorem (sparse **NP**-hard sets imply $\mathbf{P} = \mathbf{NP}$) (`24-mahaneys-theorem`)
- [x] Cook–Levin Theorem (SAT and 3SAT are **NP**-complete) (`27-cook-levin-theorem`)
- [x] TQBF is **PSPACE**-complete & Tree Evaluation space recursion (`28-tqbf-pspace-complete`)
- [x] The Nondeterministic Time Hierarchy Theorem — Žák's Lazy Diagonalization (`45-nondeterministic-time-hierarchy`)
- [x] The Borodin–Trakhtenbrot Gap Theorem (`51-borodin-trakhtenbrot-gap-theorem`)
- [x] Blum's Speedup Theorem (`52-blum-speedup-theorem`)
- [x] Fortnow's Time-Space Lower Bound for SAT (`55-fortnow-time-space-sat`)
- [x] The Aaronson–Wigderson Algebrization Barrier (`57-aaronson-wigderson-algebrization`)
- [x] Reingold's Theorem ($\mathrm{USTCON} \in \mathbf{L}$): Rotation Maps & Zig-Zag Product (`61-reingold-ustcon-in-l`)
- [x] Fortune's Theorem — Sparse **coNP**-Hard Sets (`91-fortunes-theorem-sparse-conp`)
- [x] Schöning's Low Hierarchy Theorem (`92-schonings-low-hierarchy`)
- [x] Karp's $\mathrm{3SAT} \le_p \mathrm{3COL}$ and $\mathrm{3SAT} \le_p \mathrm{HAMCYCLE}$ (`97-karp-3sat-3col-hamcycle`)
- [x] Black–White Pebbling Games and Time–Space Tradeoffs (`98-black-white-pebbling-tradeoffs`)
- [x] Schaefer's Dichotomy Theorem (`101-schaefers-dichotomy-theorem`)
- [x] Berman–Hartmanis Padding Lemma & Isomorphism Theorem (`102-berman-hartmanis-isomorphism`)
- [x] Fine-Grained Complexity: $\mathrm{SETH} \implies \mathrm{OVH}$ & Sparsification Core (`103-seth-orthogonal-vectors-sparsification`)
- [x] Chandra–Kozen–Stockmeyer Theorem ($\mathbf{AP} = \mathbf{PSPACE}$, $\mathbf{AL} = \mathbf{P}$) (`104-chandra-kozen-stockmeyer-alternation`)
- [x] Downey–Fellows Parameterized Complexity: $\mathbf{FPT} \iff$ Kernelization & Buss's Kernel (`105-downey-fellows-fpt-kernelization`)
- [x] PPAD End-of-the-Line & Sperner's Lemma Core (`122-sperner-lemma-ppad`)
- [x] Linear Speedup & Tape Compression Theorems (`129-linear-speedup-tape-compression`)
- [x] Hopcroft–Paul–Valiant Theorem (DTIME(T) ⊆ DSPACE(T / log T) Pebbling Core) (`130-hopcroft-paul-valiant-pebbling`)
- [x] PLS (Polynomial Local Search) & Local Max-Cut Existence (`131-pls-local-search-complexity`)
- [x] Papadimitriou's TFNP Hierarchy (PPA, PPAD ⊆ PPA & PPP) (`132-papadimitriou-tfnp-hierarchy`)
- [x] Approximation Algorithms & Gap-Producing Reductions (`133-approximation-gap-reductions`)
- [x] Translational Lemma & Hierarchy Collapse (`154-translational-lemma-hierarchy-collapse`)
- [x] Book's Tally Language Theorem (`155-books-tally-language-theorem`)
- [x] Karp's 3-SAT → Subset-Sum → Partition Reductions (`156-karp-subset-sum-partition`)
- [x] Comparison Sorting Lower Bound & Adversary Bound (`157-comparison-sorting-lower-bound`)
- [x] Fine-Grained APSP ↔ Min-Plus Product ↔ Negative Triangle Equivalence (`158-apsp-negative-triangle-equivalence`)
- [x] Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum) (`179-fine-grained-3sum-reductions`)
- [x] Karp's Set Cover, Hitting Set Duality & Exact Cover Reductions (`180-karp-set-cover-hitting-set-x3c`)
- [x] Linear Programming Weak Duality & Complementary Slackness (`181-lp-weak-duality-complementary-slackness`)
- [x] Max-Flow Min-Cut Theorem (Ford–Fulkerson Augmenting-Path Core) (`182-max-flow-min-cut-ford-fulkerson`)
- [x] Hall's Marriage Theorem & König's Bipartite Matching–Vertex Cover Duality (`183-hall-marriage-konig-bipartite`)

### Circuit Complexity, Non-Uniformity & Barriers
- [x] Shannon Counting Lower Bound & Circuit Prefix Embedding (`11-shannon-counting-circuit-hierarchy`)
- [x] Weak Karp–Lipton Theorem ($\mathrm{SAT} \in \mathbf{P/poly}$ decision-to-search & lexicographic minimality) (`12-weak-karp-lipton`)
- [x] Lower Bounds for Parity in Restricted Models: Depth-2 Circuits & Khrapchenko's Formula Bound (`15-parity-depth2-khrapchenko`)
- [x] Barrington's Theorem (bounded-width branching programs characterize $\mathbf{NC}^1$) (`20-barringtons-theorem`)
- [x] Full Karp–Lipton Theorem ($\mathbf{NP} \subseteq \mathbf{P/poly} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$) (`22-full-karp-lipton`)
- [x] Kannan's Theorem & Meyer's Theorem (`23-kannan-and-meyer-theorems`)
- [x] CVP is **P**-complete & the class **NC** (`29-cvp-p-complete-and-nc`)
- [x] $\mathrm{PARITY} \notin \mathbf{AC}^0$ (Smolensky's Polynomial Method over $\mathbb{F}_3$) (`31-parity-not-in-ac0`)
- [x] The Razborov–Rudich Natural Proofs Barrier (`38-razborov-rudich-natural-proofs`)
- [x] Huang's Sensitivity Theorem ($s(f) \ge \sqrt{\deg(f)}$) (`41-huangs-sensitivity-theorem`)
- [x] The Erdős–Rado Sunflower Lemma & Monotone Approximation Framework (`44-sunflower-lemma-monotone-circuits`)
- [x] Håstad's Switching Lemma & Canonical Decision Trees (`47-hastad-switching-lemma`)
- [x] The Razborov–Smolensky Theorem ($\mathrm{MOD}_2 \notin \mathbf{AC}^0[p]$ for Every Odd Prime *p*) (`53-razborov-smolensky-modq-ac0p`)
- [x] Ryan Williams's Theorem ($\mathbf{NEXP} \not\subseteq \mathbf{ACC}^0$: Algorithms to Lower Bounds) (`59-williams-nexp-not-in-acc0`)
- [x] Spira's Formula Depth Balancing Theorem (`68-spira-formula-balancing`)
- [x] Razborov's Monotone Circuit Lower Bound for CLIQUE (`79-razborov-monotone-clique`)
- [x] VSBR Algebraic Circuit Depth Reduction (`82-vsbr-depth-reduction`)
- [x] Fourier Analysis on the Boolean Cube: Parseval, Plancherel & Total Influence (`106-boolean-fourier-parseval-influence`)
- [x] Low-Degree Fourier Concentration & Junta Characterization (`107-fourier-concentration-junta`)
- [x] Nečiporuk's Formula Size Lower Bound (`109-neciporuk-formula-lower-bound`)
- [x] Andreev's Formula Shrinkage & Universal Function Framework (`110-andreev-formula-shrinkage`)
- [x] The Baur–Strassen Theorem (Reverse-Mode AD & Partial Derivatives) (`118-baur-strassen-theorem`)
- [x] Lupanov's Circuit Upper Bound Framework (`134-lupanov-circuit-upper-bound`)
- [x] Bonami–Beckner Hypercontractivity (2,4)-Inequality (`135-bonami-beckner-hypercontractivity`)
- [x] Arrow's Impossibility Theorem & Kalai's Fourier Characterization (`136-arrows-impossibility-fourier`)
- [x] Strassen's Matrix Multiplication Algorithm (7 Recursive Products) (`137-strassen-matrix-multiplication`)
- [x] Post's Functional Completeness Theorem & Maximal Clones (`159-posts-functional-completeness`)
- [x] Minsky–Papert Perceptrons Theorem (Parity PTF Degree ≥ n) (`160-minsky-papert-perceptrons`)
- [x] Gate-Elimination Circuit Lower Bounds (Schnorr 2n − 2) (`161-gate-elimination-circuit-lower-bound`)
- [x] Ben-Or–Cleve Algebraic Formulas via 3×3 Iterated Matrix Products (`162-ben-or-cleve-algebraic-formulas`)
- [x] Monotone Karchmer–Wigderson Games (Monotone Formula Depth = Monotone KW Communication) (`184-monotone-karchmer-wigderson-games`)
- [x] Constant-Depth Threshold Circuits (TC⁰): Symmetric Functions & PARITY via Majority Gates (`185-tc0-threshold-circuits-symmetric-parity`)
- [x] Alon's Combinatorial Nullstellensatz (Non-Vanishing Theorem on Finite Grids) (`186-alon-combinatorial-nullstellensatz`)
- [x] Algebraic Branching Programs (ABPs) & Valiant's Formula-to-ABP Simulation (`187-algebraic-branching-programs-valiant`)

### Randomness, Derandomization, Expanders & Counting Complexity
- [x] The Schwartz–Zippel Lemma (`05-schwartz-zippel-lemma`)
- [x] Sipser–Gács–Lautemann Theorem ($\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$) (`17-sipser-gacs-lautemann`)
- [x] Valiant–Vazirani Isolation Lemma (`18-valiant-vazirani-isolation`)
- [x] Random Self-Reducibility of the Permanent (Lipton 1991) (`21-permanent-random-self-reducibility`)
- [x] Toda's Theorem: Modulus-Amplifying Polynomials & $\mathbf{PH} \subseteq \mathbf{P}^{\sharp\mathbf{P}}$ (`36-toda-polynomial-mod-amplification`)
- [x] The Nisan–Wigderson PRG & Hardness vs. Randomness (`40-nisan-wigderson-prg`)
- [x] The Goldreich–Levin Hardcore Predicate Theorem (`43-goldreich-levin-hardcore`)
- [x] The Alon–Chung Expander Mixing Lemma & Random-Walk **RP** Amplification (`46-expander-mixing-lemma-rp`)
- [x] Valiant's Theorem: Permanent, Cycle Covers & XOR Gadget Cancellation (`49-valiant-permanent-sharpp`)
- [x] Impagliazzo's Hardcore Lemma & Hardcore-to-XOR Amplification (`50-impagliazzo-hardcore-lemma`)
- [x] Adleman's Theorem ($\mathbf{BPP} \subseteq \mathbf{P/poly}$) (`56-adlemans-theorem-bpp-ppoly`)
- [x] Counting Complexity: **#P** Closure, $\mathbf{PP} = \mathbf{coPP}$ & $\mathbf{PP} \subseteq \mathbf{PSPACE}$ (`62-toda-valiant-counting-classes`)
- [x] Yao's XOR Lemma — Hardness Amplification from Hardcore Sets (`64-yaos-xor-lemma`)
- [x] Sipser–Spielman Expander Codes — Linear-Time Decoding (`66-sipser-spielman-expander-codes`)
- [x] Nisan's Space-Bounded PRG — $\mathbf{BPL} \subseteq \mathbf{DSPACE}(\log^2 n)$ (`69-nisan-space-prg`)
- [x] Stockmeyer's Approximate Counting Theorem (`73-stockmeyer-approximate-counting`)
- [x] Alon–Matias–Szegedy (AMS) $F_2$ Streaming Sketch (`81-ams-f2-streaming-sketch`)
- [x] Pairwise-Independent Hitting Sets, Chebyshev & **RP** Amplification (`99-pairwise-hitting-chebyshev`)
- [x] The Leftover Hash Lemma (Universal Hashing & $L_2$ Extraction) (`119-leftover-hash-lemma`)
- [x] Yao's Next-Bit Test Theorem (`120-yaos-next-bit-test`)
- [x] Goldreich–Goldwasser–Micali (GGM) PRF Construction (`121-ggm-prf-construction`)
- [x] Luby–Rackoff 3-Round Feistel PRP Construction (`138-luby-rackoff-feistel-prp`)
- [x] Shamir's Threshold Secret Sharing (`139-shamir-secret-sharing`)
- [x] Singleton Bound, Unique Decoding Radius & Reed–Solomon MDS Codes (`140-reed-solomon-singleton-decoding`)
- [x] Discrete Cheeger Inequality (Spectral Gap ≤ 2h(G)) (`141-discrete-cheeger-inequality`)
- [x] Misra–Gries Heavy Hitters & Count–Min Streaming Sketch (`143-misra-gries-count-min-streaming`)
- [x] Lovász Local Lemma & Moser–Tardos Entropy Compression (`144-lovasz-local-lemma-moser-tardos`)
- [x] Hamming Sphere-Packing & Gilbert–Varshamov Coding Bounds (`163-hamming-gilbert-varshamov-bounds`)
- [x] Plotkin Bound & Walsh–Hadamard Code Tightness (`164-plotkin-bound-hadamard-codes`)
- [x] Johnson–Lindenstrauss Rademacher Moment Core & Concentration (`165-johnson-lindenstrauss-moment-core`)
- [x] Blum–Micali PRG Length Extension via Hybrid Argument (`166-blum-micali-prg-extension`)
- [x] k-Wise Independent Moment & Tail Bounds (Pairwise & 4-Wise) (`167-kwise-independent-tail-bounds`)
- [x] Hoeffding-Style Integer MGF Concentration for Bounded Independent Sums (`188-hoeffding-integer-mgf-concentration`)
- [x] Mantel's & Turán's Extremal Graph Theorems (`189-mantel-turan-extremal-graph-theorems`)
- [x] Ramsey's Theorem & the Erdős–Szekeres Binomial Upper Bound (`190-ramsey-erdos-szekeres-bound`)
- [x] Carter–Wegman 2-Universal Hashing & Expected Collision Bound (`191-carter-wegman-2universal-hashing`)
- [x] Pedersen Commitment Scheme (Perfect Hiding & Discrete-Log Binding) (`192-pedersen-commitment-hiding-binding`)

### Interactive Proofs, Zero-Knowledge & PCPs
- [x] Linearity Testing: The Blum–Luby–Rubinfeld (BLR) Test (`19-blr-linearity-testing`)
- [x] Graph Non-Isomorphism ($\mathrm{GNI} \in \mathbf{IP}$), $\mathbf{IP} \subseteq \mathbf{PSPACE}$, and Two-Prover $\mathbf{MIP} \subseteq \mathbf{NEXP}$ (`32-ip-gni-pspace-mip`)
- [x] Public Coins: Goldwasser–Sipser Protocol & $\mathrm{GNI} \in \mathbf{AM}$ (`33-goldwasser-sipser-gni-am`)
- [x] Zero-Knowledge Proofs for Graph Isomorphism and 3-Colouring (`34-zero-knowledge-gi-3col`)
- [x] The Sum-Check Protocol & Shamir's Theorem ($\mathbf{IP} = \mathbf{PSPACE}$) (`35-sum-check-protocol-ip-pspace`)
- [x] The Exponential-Length Hadamard PCP ($\mathbf{NP} \subseteq \mathbf{PCP}(\mathrm{poly}(n), O(1))$) (`39-hadamard-pcp`)
- [x] Low-Degree Testing & Local Self-Correction — Rubinfeld–Sudan (`48-low-degree-testing-rubinfeld-sudan`)
- [x] The Boppana–Håstad–Zachos Theorem ($\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$) (`54-boppana-hastad-zachos-gi-ph`)
- [x] Dinur's PCP Gap Amplification Theorem (`58-dinur-pcp-gap-amplification`)
- [x] Raz's Parallel Repetition Framework & Fortnow–Feige–Lovász Counterexample (`60-raz-parallel-repetition-core`)
- [x] Håstad's 3-Bit PCP & Optimal 7/8 Max-3SAT Inapproximability (`70-hastad-3bit-pcp-max3sat`)
- [x] Babai's Round-Collapse Theorem (MA ⊆ AM) (`142-babai-am-round-collapse`)
- [x] Schnorr Sigma Protocol (Completeness, Special Soundness & Perfect HVZK) (`168-schnorr-sigma-protocol-hvzk`)
- [x] Pointcheval–Stern / Bellare–Neven Forking & Heavy-Row Splitting Lemma (`169-forking-heavy-row-splitting-lemma`)
- [x] Cramer–Damgård–Schoenmakers (CDS) OR-Composition of Sigma Protocols (`193-cds-sigma-or-composition`)
- [x] 1-out-of-2 Oblivious Transfer & Yao's Garbled Gate Correctness Core (`194-oblivious-transfer-yao-garbled-gate`)

### Communication, Query, Average-Case, Proof & Descriptive Complexity
- [x] Deterministic Communication Complexity: Rectangles, Fooling Sets & $D(\mathrm{EQ}_n) \ge n$ (`06-communication-complexity-fooling-sets`)
- [x] Karchmer–Wigderson Games (Circuit Depth Equals Communication) (`13-karchmer-wigderson-games`)
- [x] Deterministic Communication Complexity: Log-Rank Lower Bound (`25-communication-log-rank`)
- [x] Randomized Communication Complexity: Equality (Public vs. Private Coins) & Newman's Theorem (`26-randomized-comm-newman`)
- [x] Average-Case Complexity: Levin's Average-**P**, **DistNP** & Domination (`30-average-case-levin-distnp`)
- [x] Yao's Minimax Principle & Distributional Query Complexity (`37-yao-minimax-principle`)
- [x] The Polynomial Method in Query Complexity (`42-polynomial-method-query-complexity`)
- [x] Ben-Sasson–Wigderson Resolution Width–Size Tradeoff (`74-resolution-width-size-bsw`)
- [x] Haken's Resolution Lower Bound for $\mathrm{PHP}_n^{n+1}$ (`75-haken-php-resolution`)
- [x] Fagin's Theorem — $\mathbf{NP} = \mathbf{SO}\exists$ (`77-fagins-theorem-np-so`)
- [x] Ehrenfeucht–Fraïssé Games & $\mathrm{EVEN} \notin \mathbf{FO}$ (`78-ehrenfeucht-fraisse-games`)
- [x] Immerman–Vardi Theorem — $\mathbf{P} = \mathbf{FO}(\mathrm{LFP})$ (`80-immerman-vardi-p-lfp`)
- [x] Tseitin Resolution Width Lower Bound (`90-tseitin-resolution-width`)
- [x] Grädel's Theorem — $\mathbf{NL} = \mathbf{SO}\text{-Krom}$ (`93-gradels-theorem-nl-so-krom`)
- [x] The First-Order 0–1 Law on Random Graphs (`94-fo-zero-one-law-random-graphs`)
- [x] Nisan–Szegedy Query Complexity: Sensitivity, Block Sensitivity & Certificates (`108-nisan-szegedy-degree-block-sensitivity`)
- [x] Set Disjointness Communication Lower Bound ($\mathrm{DISJ}_n$) (`111-disjointness-communication-lower-bound`)
- [x] One-Way Communication Lower Bound for $\mathrm{INDEX}_n$ & Streaming Space Bound (`112-index-one-way-communication-streaming`)
- [x] Aho–Ullman–Yannakakis Theorem ($\mathbf{P}^{cc} = \mathbf{NP}^{cc} \cap \mathbf{coNP}^{cc}$) (`113-aho-ullman-yannakakis-communication-hierarchy`)
- [x] Nisan's Certificate Complexity Bound ($C(f) \le \mathrm{bs}(f) \cdot s(f)$) (`114-sensitivity-block-sensitivity-certificate`)
- [x] Krajíček–Pudlák–Sgall Feasible Interpolation for Resolution (`115-feasible-interpolation-resolution`)
- [x] Polynomial Calculus Degree Lower Bound Framework (`116-polynomial-calculus-degree-lower-bound`)
- [x] The Cook–Reckhow Theorem (Propositional Proof Systems & $\mathbf{NP} = \mathbf{coNP}$) (`117-cook-reckhow-theorem`)
- [x] Lindsey's Lemma & Inner Product (IP₂) Communication Lower Bound (`145-lindsey-lemma-ip-discrepancy`)
- [x] Cutting Planes Proof System & Polynomial-Size PHP Refutation (`146-cutting-planes-chvatal-gomory`)
- [x] Extended Frege Conservativity & Tseitin Circuit Simulation (`147-frege-extended-frege-tseitin`)
- [x] Nullstellensatz Proof System (Soundness & Parity Degree Lower Bound) (`170-nullstellensatz-proof-system`)
- [x] Sum-of-Squares (Positivstellensatz) Soundness & Pseudo-Expectation Duality Barrier (`171-sum-of-squares-pseudo-expectation`)
- [x] Ehrenfeucht–Fraïssé Games, Hanf Locality & Graph Connectivity ∉ FO (`172-hanf-locality-connectivity-not-fo`)
- [x] Büchi–Elgot–Trakhtenbrot Core (DFA Acceptance Defined in Existential MSO Logic) (`195-buchi-elgot-trakhtenbrot-mso-regular`)
- [x] Randomized Query Complexity Lower Bound for PARITY (Yao's Minimax Core) (`196-randomized-query-parity-lower-bound`)
- [x] DPLL Soundness, Completeness & Equivalence to Tree-Like Resolution (`197-dpll-soundness-completeness-resolution`)

### Quantum Complexity
- [x] Ambainis's Quantum Adversary Bound (`65-ambainis-quantum-adversary`)
- [x] BBBV $\Omega(\sqrt{N})$ Quantum Search Lower Bound (`76-bbbv-quantum-search-lower-bound`)
- [x] Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$) (`87-aaronson-pp-postbqp`)
- [x] Nayak's Quantum Random Access Code Lower Bound (`88-nayak-quantum-rac-bound`)
- [x] Deutsch–Jozsa & Simon's Quantum Query Separations (`89-simon-deutsch-jozsa-separations`)
- [x] Grover's Algorithm: Reflection Dynamics & Zalka Optimality Core (`123-grover-amplitude-recurrence`)
- [x] Holevo's Capacity Bound Core (Orthogonal State Packing & Unitary Invariance) (`124-holevo-quantum-communication-core`)
- [x] Quantum No-Cloning Theorem & Exact Quantum Teleportation (`148-no-cloning-quantum-teleportation`)
- [x] Bell–CHSH Inequality (≤ 2) & Tsirelson's Quantum Bound (≤ 2√2) (`149-chsh-bell-tsirelson-bound`)
- [x] Bernstein–Vazirani Quantum Query Separation (1 vs. n Queries) (`150-bernstein-vazirani-separation`)
- [x] Superdense Coding & Bell-Basis Orthonormality (`173-superdense-coding-bell-basis`)
- [x] Shor's Order-Finding-to-Factoring Reduction & QFT Interference Core (`174-shor-order-finding-factoring-core`)
- [x] Gottesman–Knill Theorem (Clifford Simulation in Symplectic GF(2)^{2n}) (`175-gottesman-knill-clifford-simulation`)
- [x] Clifford+T Gate Algebra over ℤ[√2, i] & Non-Cliffordness of the T Gate (`198-clifford-t-gate-algebra-non-clifford`)
- [x] Quantum Error Correction: 3-Qubit Bit/Phase-Flip Codes & 9-Qubit Shor Code Core (`199-quantum-error-correction-shor-code`)
- [x] Quantum Phase Estimation (QPE) Exact Dyadic Eigenphase Recovery (`200-quantum-phase-estimation-dyadic`)

---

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

## Author & License

Maintained by **Rajath Gadagkar**. Released under the [MIT License](LICENSE).
