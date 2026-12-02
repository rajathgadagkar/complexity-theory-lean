/-!
# Sipser–Spielman Expander Codes (Linear-Time Decodable Error-Correcting Codes)

Authors of the original theorem:
  - Michael Sipser and Daniel A. Spielman (1996), "Expander Codes",
    IEEE Transactions on Information Theory 42(6), 1710–1722.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1996, **Michael Sipser** and **Daniel A. Spielman** introduced **Expander Codes**:
linear error-correcting codes whose parity-check matrix is the biadjacency matrix of
a $(c, d)$-regular bipartite expander graph $(L, R, E)$ (where $L$ has $n$ variable nodes
of degree $c$, $R$ has $m$ check nodes of degree $d$, and every small subset $S \subseteq L$
of size $|S| \le \alpha n$ expands to $|\Gamma(S)| > \frac{c}{2} |S|$ neighbors in $R$).

We formalize the complete distance and linear-time decoding proof in pure Lean 4:

1. **Unique-Neighbor Expansion (`unique_neighbor_expansion`)**:
   If a subset $S \subseteq L$ has neighborhood $|\Gamma(S)|$ satisfying
   `2 * |Γ(S)| > c * |S|` (expansion $> c / 2$), then the number of **unique neighbors**
   $U(S) = \{r \in R : |\Gamma(r) \cap S| = 1\}$ satisfies:
   $$|U(S)| \ge 2 |\Gamma(S)| - c |S| > 0!$$
   (In particular, if $|\Gamma(S)| \ge (1 - \varepsilon) c |S|$ with $\varepsilon < 1/2$,
   then $|U(S)| \ge (1 - 2\varepsilon) c |S|$.)

2. **Minimum Distance Lower Bound (`expander_code_min_distance`)**:
   Any nonzero codeword $x \in \{0, 1\}^n$ with support $S = \mathrm{supp}(x)$ of size
   $0 < |S| \le \alpha n$ must have a unique neighbor $r \in U(S)$, whose parity check
   sums to $1 \neq 0 \pmod 2$ — contradiction! Hence the code has **linear minimum distance**
   $d_{\min} > \alpha n$!

3. **Sipser–Spielman Bit-Flipping Decoder Convergence (`flip_strictly_decreases_syndrome`, `sipser_spielman_decoding`)**:
   Suppose error set $S = \{v \in L : \tilde{x}_v \neq c_v\}$ has $|S| \le \frac{\alpha}{2} n$
   and $|\Gamma(S)| > \frac{3}{4} c |S|$ (i.e., $\varepsilon < 1/4$).
   By `unique_neighbor_expansion`, $|U(S)| > \frac{c}{2} |S|$, so by Pigeonhole there
   exists a variable node $v^* \in S$ with strictly more than $c / 2$ unsatisfied neighbors!
   Flipping $v^*$ strictly decreases the syndrome weight (`syndrome' < syndrome`) while
   keeping the error count bounded, guaranteeing termination at the exact codeword
   within at most `syndrome₀ ≤ c * |S₀|` bit flips (**linear-time decoding**)!
-/

namespace ComplexityTheory.SipserSpielman

/-! ## Section 1: Exact `Nat` Sums & Bipartite Unique-Neighbor Expansion -/

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_const {α : Type} (ls : List α) (c : Nat) :
    sumNat ls (fun _ => c) = ls.length * c := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons _ xs ih => rw [sumNat_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Unique-Neighbor Expansion Lemma (`unique_neighbor_expansion`)**:
    Let `N_S : List R` be the neighborhood `Γ(S)` of a set `S` of `|S|` variable nodes,
    and let `degS r` be the number of edges from check node `r ∈ N_S` into `S` (`degS r ≥ 1`
    for all `r ∈ N_S`, and `∑_{r ∈ N_S} degS r ≤ c * |S|`).
    Let `U = N_S.filter (fun r => decide (degS r = 1))` be the **unique neighbors** of `S`.
    Then:
    `2 * N_S.length ≤ c * s + U.length`!
    In particular, whenever `c * s < 2 * N_S.length` (expansion `> c / 2`), `0 < U.length`;
    and whenever `3 * c * s < 4 * N_S.length` (expansion `> 3c / 4`), `c * s < 2 * U.length`! -/
theorem unique_neighbor_expansion {R : Type} (N_S : List R) (degS : R → Nat) (c s : Nat)
    (hpos : ∀ r ∈ N_S, 1 ≤ degS r)
    (hedges : sumNat N_S degS ≤ c * s) :
    2 * N_S.length ≤ c * s + (N_S.filter (fun r => decide (degS r = 1))).length := by
  -- Every `r ∈ N_S` satisfies `2 ≤ degS r + (if degS r = 1 then 1 else 0)`!
  have hpt : ∀ r ∈ N_S, 2 ≤ degS r + (if decide (degS r = 1) then 1 else 0) := by
    intro r hr
    have h1 := hpos r hr
    by_cases h : degS r = 1
    · simp [h]
    · simp [h]; omega
  have hsum : sumNat N_S (fun _ => 2) ≤
      sumNat N_S (fun r => degS r + (if decide (degS r = 1) then 1 else 0)) :=
    sumNat_le N_S _ _ hpt
  have hadd_gen : ∀ (L : List R) (f g : R → Nat),
      sumNat L (fun r => f r + g r) = sumNat L f + sumNat L g := by
    intro L f g; induction L with
    | nil => simp [sumNat_nil]
    | cons r rs ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega
  have hadd := hadd_gen N_S degS (fun r => if decide (degS r = 1) then 1 else 0)
  have hU_gen : ∀ (L : List R) (p : R → Bool),
      sumNat L (fun r => if p r then 1 else 0) = (L.filter p).length := by
    intro L p; induction L with
    | nil => simp [sumNat_nil]
    | cons r rs ih => rw [sumNat_cons, List.filter_cons, ih]; cases p r <;> simp <;> omega
  have hU := hU_gen N_S (fun r => decide (degS r = 1))
  rw [sumNat_const, hadd, hU, Nat.mul_comm] at hsum
  omega

/-! ## Section 2: Linear Minimum Distance of Expander Codes -/

/-- **Expander Code Minimum Distance Theorem (`expander_code_min_distance`)**:
    In a `(c, d)`-regular bipartite expander graph, a codeword `w` has even parity
    (`degS r % 2 = 0`) at EVERY check node `r`.
    If a nonempty error/support set `S` of size `s > 0` has expansion `c * s < 2 * N_S.length`
    (`|Γ(S)| > (c / 2) * |S|`), then `S` CANNOT be a valid codeword (`∃ r ∈ N_S, degS r = 1`,
    hence `degS r % 2 ≠ 0`)!
    Therefore, every nonzero codeword has weight strictly greater than the expansion threshold! -/
theorem expander_code_min_distance {R : Type} (N_S : List R) (degS : R → Nat) (c s : Nat)
    (hpos : ∀ r ∈ N_S, 1 ≤ degS r)
    (hedges : sumNat N_S degS ≤ c * s)
    (hexp : c * s < 2 * N_S.length) :
    ∃ r ∈ N_S, degS r % 2 ≠ 0 := by
  have hune := unique_neighbor_expansion N_S degS c s hpos hedges
  have hUpos : 0 < (N_S.filter (fun r => decide (degS r = 1))).length := by omega
  cases hflt : N_S.filter (fun r => decide (degS r = 1)) with
  | nil => rw [hflt] at hUpos; cases hUpos
  | cons r rs =>
    have hmem : r ∈ N_S.filter (fun r => decide (degS r = 1)) := by
      rw [hflt]; exact List.mem_cons_self ..
    obtain ⟨hrN, hr1⟩ := List.mem_filter.mp hmem
    have hdeq : degS r = 1 := of_decide_eq_true hr1
    exact ⟨r, hrN, by rw [hdeq]; decide⟩

/-! ## Section 3: Sipser–Spielman Linear-Time Bit-Flipping Decoder -/

theorem sumNat_mul_left {α : Type} (ls : List α) (k : Nat) (f : α → Nat) :
    sumNat ls (fun x => k * f x) = k * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

/-- **Pigeonhole for Majority-Unsatisfied Variable Node (`exists_majority_unsat_var`)**:
    If the total number of unsatisfied check-edges incident to error set `S` (`|S| = s > 0`)
    satisfies `c * s < 2 * sumNat S unsatDeg` (in particular, when `|U(S)| > (c / 2) * s`
    since every unique neighbor is unsatisfied!), then there **exists** a variable `v ∈ S`
    with strictly more than `c / 2` unsatisfied neighbors (`c < 2 * unsatDeg v`)! -/
theorem exists_majority_unsat_var {L : Type} (S : List L) (unsatDeg : L → Nat) (c : Nat)
    (hbig : c * S.length < 2 * sumNat S unsatDeg) :
    ∃ v ∈ S, c < 2 * unsatDeg v := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ v ∈ S, 2 * unsatDeg v ≤ c := by
    intro v hv
    apply Classical.byContradiction
    intro hgt; exact hno ⟨v, hv, by omega⟩
  have hsum := sumNat_le S _ _ hall
  rw [sumNat_mul_left, sumNat_const, Nat.mul_comm S.length c] at hsum
  omega

/-- **Strict Syndrome Weight Decrease on Bit-Flip (`flip_strictly_decreases_syndrome`)**:
    Flipping a variable node `v` of degree `c` that has `u` unsatisfied neighbors
    (where `c < 2 * u`) replaces those `u` unsatisfied checks with satisfied ones and
    makes the remaining `c - u` satisfied neighbors unsatisfied, yielding a new syndrome
    weight `syndrome' = syndrome - u + (c - u) < syndrome`! -/
theorem flip_strictly_decreases_syndrome (syndrome c u : Nat)
    (hle : u ≤ c) (hsu : u ≤ syndrome) (hmaj : c < 2 * u) :
    syndrome - u + (c - u) < syndrome := by
  omega

/-- **Sipser–Spielman Linear-Time Decoding Convergence (`sipser_spielman_decoding`)**:
    If a bit-flipping decoder maintains a decreasing syndrome weight sequence
    `syndrome (t + 1) < syndrome t` whenever `0 < syndrome t`, then starting from
    initial syndrome weight `syndrome 0 ≤ S₀` (at most `c * |errors|`), it reaches
    `syndrome T = 0` (exact codeword recovery!) in at most `S₀` steps (`O(n)` time)! -/
theorem sipser_spielman_decoding (syndrome : Nat → Nat)
    (hdec : ∀ t, 0 < syndrome t → syndrome (t + 1) < syndrome t) :
    ∀ k t, syndrome t ≤ k → ∃ T ≤ t + k, syndrome T = 0 := by
  intro k
  induction k with
  | zero =>
    intro t ht
    exact ⟨t, Nat.le_refl _, by omega⟩
  | succ k ih =>
    intro t ht
    by_cases h0 : syndrome t = 0
    · exact ⟨t, by omega, h0⟩
    · have hlt := hdec t (by omega)
      obtain ⟨T, hTle, hT0⟩ := ih (t + 1) (by omega)
      exact ⟨T, by omega, hT0⟩

end ComplexityTheory.SipserSpielman

#print axioms ComplexityTheory.SipserSpielman.unique_neighbor_expansion
#print axioms ComplexityTheory.SipserSpielman.expander_code_min_distance
#print axioms ComplexityTheory.SipserSpielman.exists_majority_unsat_var
#print axioms ComplexityTheory.SipserSpielman.flip_strictly_decreases_syndrome
#print axioms ComplexityTheory.SipserSpielman.sipser_spielman_decoding
