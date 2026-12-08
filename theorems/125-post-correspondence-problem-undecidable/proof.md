# Post's Correspondence Problem (PCP) — $\mathrm{MPCP} \le_m \mathrm{PCP}$ Reduction (1946)

## Historical Context

Emil L. Post (1946) introduced the **Post Correspondence Problem (PCP)** — given a finite set of dominoes $(t_i, b_i)$ over a finite alphabet $\Sigma$, decide whether a nonempty sequence of dominoes has equal top and bottom concatenations — and proved it undecidable. In the standard two-stage proof (e.g., Sipser Theorem 5.15), Turing machine halting reduces to Modified PCP ($\mathrm{MPCP}$, where the match must begin with a designated start domino $d_0$), and $\mathrm{MPCP}$ reduces to $\mathrm{PCP}$ via star-interleaving with two fresh delimiter symbols $\star$ and $\diamond$.

## Proof Walkthrough

1. **Star-Interleaving Encoding (`PCPSym`, `starL`, `starR`, `mpcpToPcp`)**:
   - Extend $\Sigma$ with fresh delimiters `.star` ($\star$) and `.endMark` ($\diamond$).
   - Define `starL w` (insert $\star$ before every symbol) and `starR w` (insert $\star$ after every symbol), satisfying `starL w ++ [★] = ★ :: starR w`.
   - Build `mpcpToPcp d₀ D` from the start domino `(starL d₀.1, ★ :: starR d₀.2)`, the end domino `([★, ◆], [◆])`, and regular dominoes `(starL d.1, starR d.2)` for each $d \in D$.

2. **Soundness (`mpcp_to_pcp_sound`)**:
   - Any MPCP match `d₀ :: rest` maps to `startDom d₀ :: rest.map regDom ++ [endDom]`, whose top and bottom both equal `(★ :: starR W) ++ [◆]`.

3. **Completeness (`pcp_to_mpcp_complete`, `mpcp_iff_pcp`)**:
   - Comparing the first symbol of `concatTop` and `concatBot` forces any PCP match to start with `startDom d₀`.
   - Counting $\star$ symbols versus $\Sigma$-characters forces `endDom` to appear in the tail; splitting at the first `endDom` and comparing prefixes before the first $\diamond$ yields `concatTop (startDom d₀ :: pref) ++ [★] = concatBot (startDom d₀ :: pref)`.
   - Since `concatTop` never contains two adjacent $\star$ symbols (`not_hasAdjStar_starL_end`), `startDom d₀` cannot reappear in `pref` (otherwise a nonempty bottom ending in $\star$ followed by `★ :: starR d₀.2` creates adjacent $\star\star$).
   - Every domino in `pref` is therefore a regular domino `regDom d` ($d \in D$), and stripping delimiters via `stripSyms` recovers an exact MPCP match.

## Lean 4 Formalization Mapping

- `PCPSym`, `Domino`, `concatTop`, `concatBot`, `HasPCPMatch`, `HasMPCPMatch`, `starL`, `starR`, `stripSyms`, `startDom`, `regDom`, `endDom`, `mpcpToPcp`, `hasAdjStar`.
- `mpcp_to_pcp_sound`, `pcp_to_mpcp_complete`, `mpcp_iff_pcp`.
