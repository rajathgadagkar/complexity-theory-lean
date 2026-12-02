# Håstad's Switching Lemma & Canonical Decision Trees

## Historical Context

In 1986, **Johan Håstad** proved the **Switching Lemma** in *"Almost Optimal Lower Bounds for Small Depth Circuits"* (STOC 1986, pp. 6–20), sharpening the earlier $\mathbf{AC}^0$ lower bounds of Ajtai (1983), Furst–Saxe–Sipser (1984), and Yao (1985) to an optimal exponential size bound $2^{\Omega(n^{1/(d-1)})}$ for depth-$d$ circuits computing $\mathrm{PARITY}_n$. A decade later, **Alexander A. Razborov** (1995, *"Bounded Arithmetic and Lower Bounds in Boolean Complexity"*, Feasible Mathematics II, pp. 344–386) gave the celebrated **encoding proof** of Håstad's Switching Lemma: rather than conditioning on complex events, Razborov constructs an injective encoding from "bad" restrictions (those whose canonical decision tree has depth $\ge s$) into deeper restrictions with $s$ fewer stars paired with a short advice string of length $s$.

## Formal Statement

In `Theorem.lean` (`ComplexityTheory.HastadSwitching`), we formalize the complete combinatorial core of Håstad's Switching Lemma and Razborov's encoding proof from first principles:

1. **Exact Decision-Tree Switching (`dt_to_dnf_correct`, `dt_to_dnf_width`, `dt_to_cnf_correct`, `dt_to_cnf_width`)**:
   Every Boolean decision tree $T$ of depth $s$ is computed identically by BOTH:
   - an $s$-DNF `T.toDNF` (every term has width $\le T.\mathrm{depth}$), and
   - an $s$-CNF `T.toCNF` (every clause has width $\le T.\mathrm{depth}$).
   This is the "switching" step that swaps $\bigvee$-of-$\bigwedge$ layers into $\bigwedge$-of-$\bigvee$ layers so adjacent layers of a constant-depth circuit collapse.

2. **Restrictions on DNFs (`eval_restrictDNF`)**:
   A restriction $\rho : \mathbb{N} \to \mathrm{Option\ Bool}$ fixes variables (`some b`) or leaves them free (`none`). Applying `restrictDNF ρ φ` satisfies $\mathrm{evalDNF}(\mathrm{restrictDNF}\,\rho\,\varphi, x) = \mathrm{evalDNF}(\varphi, \mathrm{applyRestriction}\,\rho\,x)$.

3. **Razborov's Injective Encoding Bound (`razborov_switching_encoding_bound`)**:
   If a duplicate-free list `Bad` of bad restrictions admits an encoding `enc : Bad → Target × Aux` with an inverse decoder `dec` (`dec (enc ρ) = ρ`), then
   $$|\mathrm{Bad}| \le |\mathrm{Target}| \cdot |\mathrm{Aux}|.$$

4. **Håstad's Switching Lemma Counting Bound (`hastad_switching_lemma`)**:
   Instantiating `Aux` with `allAdvice (4 * w) s` (exact cardinality $(4 w)^s$), any bad-restriction family admitting a Razborov canonical-tree path encoding of length $s$ for a $w$-DNF satisfies
   $$|\mathrm{Bad}| \le |\mathrm{Target}| \cdot (4 w)^s.$$

## Proof Structure

1. **DNF/CNF Switching**: Structural induction on `DTree`, using `any_and_left` and `all_or_left` to factor out the root branch literal across child terms/clauses while incrementing maximum width by at most $1$.
2. **Restriction Soundness**: Structural induction on `Term` and `DNF` proving `eval_restrictTerm` and `eval_restrictDNF`.
3. **Finite Injection Counting**: `injective_length_le` proves $|A| \le |B|$ for any injection from a duplicate-free list $A$ into $B$ via `List.erase` induction; pairing with `prodList_length` and `allAdvice_length` yields `hastad_switching_lemma`.

## Verification

- **Lean version**: `leanprover/lean4:v4.36.0` (zero external dependencies, no Mathlib).
- **Zero `sorry`, zero `native_decide`, zero custom axioms**.
- Verified with `lean theorems/47-hastad-switching-lemma/Theorem.lean` (exit code 0, zero warnings).
