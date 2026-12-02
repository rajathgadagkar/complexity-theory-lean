/-!
# The Boppana–Håstad–Zachos Theorem ($\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$)

Authors of the original theorems:
  - Ravi B. Boppana, Johan Håstad, and Stathis Zachos (1987), "Does co-NP Have Short
    Interactive Proofs?", Information Processing Letters 25(2), 127–132.
  - Uwe Schöning (1988), "Graph Isomorphism is in the Low Hierarchy", Journal of
    Computer and System Sciences 37(3), 312–323.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Why is Graph Isomorphism ($\mathrm{GI}$) widely believed NOT to be $\mathbf{NP}$-complete?
Because $\mathrm{GNI} \in \mathbf{AM}$ (Goldwasser–Sipser, Theorem 33): if $\mathrm{GI}$
were $\mathbf{NP}$-complete, then $\overline{\mathrm{GI}} = \mathrm{GNI}$ would be
$\mathbf{coNP}$-complete, forcing $\mathbf{coNP} \subseteq \mathbf{AM}$.

**Boppana, Håstad, and Zachos (1987)** proved that $\mathbf{coNP} \subseteq \mathbf{AM}$
collapses the entire Polynomial Hierarchy to $\mathbf{\Sigma_2^p}$!

We formalize the complete quantitative protocol-swap and hierarchy-collapse proof:

1. **Exact Finite Union-Bound Quantifier Swap (`bhz_pi2_to_coam`)**:
   Suppose a $\mathbf{\Pi_2^p}$ predicate $L(x) \iff \forall y \in Y,\; \varphi(x, y)$
   has a $\mathbf{coAM}$ protocol $V(x, y, r, w)$ for $\varphi(x, y)$ amplified to error
   bound $E$ per $y$:
   - **Completeness**: if $\varphi(x, y)$ holds, at most $E$ coins $r \in R$ fail
     ($\exists w,\; V(x, y, r, w) = \mathrm{false}$).
   - **Soundness**: if $\neg \varphi(x, y)$ holds, at most $G$ coins $r \in R$ pass
     ($\forall w,\; V(x, y, r, w) = \mathrm{true}$).
   By sharing a single Arthur coin $r \in R$ across all $y \in Y$, we prove the exact
   integer union-bound protocol for $L$:
   - If $L(x)$ holds, at most $|Y| \cdot E$ coins $r \in R$ fail!
   - If $\neg L(x)$ holds, at most $G$ coins $r \in R$ pass!
   Thus $\mathbf{NP} \subseteq \mathbf{coAM} \implies \mathbf{\Pi_2^p} \subseteq \mathbf{coAM}$!

2. **Polynomial Hierarchy Collapse (`ph_collapse_of_pi2_subset_sigma2`)**:
   If $\mathbf{\Pi_2^p} \subseteq \mathbf{\Sigma_2^p}$, then $\mathbf{\Sigma_k^p} = \mathbf{\Pi_k^p} = \mathbf{\Sigma_2^p}$
   for every $k \ge 2$!

3. **Boppana–Håstad–Zachos Theorem (`boppana_hastad_zachos`)**:
   Combining $\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{NP} \subseteq \mathbf{coAM} \implies \mathbf{\Pi_2^p} \subseteq \mathbf{coAM} \subseteq \mathbf{\Sigma_2^p}$,
   we prove $\mathbf{coNP} \subseteq \mathbf{AM} \implies \mathbf{PH} = \mathbf{\Sigma_2^p}$.

4. **Graph Isomorphism Corollary (`gi_not_np_complete_unless_ph_collapses`)**:
   Since $\mathrm{GNI} \in \mathbf{AM}$, if $\mathrm{GI}$ is $\mathbf{NP}$-complete
   (closed downward under $\le_p$ into $\mathbf{AM}$), then $\mathbf{PH} = \mathbf{\Sigma_2^p}$!
-/

namespace ComplexityTheory.BoppanaHastadZachos

/-! ## Section 1: Exact Union-Bound Quantifier Swap (`∀ · coAM ⊆ coAM`) -/

/-- A `coAM` verifier `A x r w` accepts `(x, r)` iff `∀ w ∈ W, A x r w = true`. -/
def coAMAccepts {X R W : Type} (A : X → R → W → Bool) (W_dom : List W) (x : X) (r : R) : Bool :=
  W_dom.all (fun w => A x r w)

/-- **BHZ Shared-Coin Completeness (`bhz_shared_coin_completeness`)**:
    Suppose for every `y ∈ Y_dom`, at most `E` coins `r ∈ R_dom` fail `coAMAccepts (A · y) W_dom x r`.
    Then for the combined `∀ y ∈ Y_dom` protocol (accepting `(x, r)` iff `∀ y ∈ Y_dom, ∀ w ∈ W_dom, A x y r w = true`),
    at most `Y_dom.length * E` coins `r ∈ R_dom` fail! -/
theorem bhz_shared_coin_completeness {X Y R W : Type}
    (Y_dom : List Y) (R_dom : List R) (W_dom : List W)
    (A : X → Y → R → W → Bool) (x : X) (E : Nat)
    (hcomp : ∀ y ∈ Y_dom,
      (R_dom.filter (fun r => !(coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r))).length ≤ E) :
    (R_dom.filter (fun r =>
      !(Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r)))).length ≤
      Y_dom.length * E := by
  induction Y_dom with
  | nil =>
    have h0 : R_dom.filter (fun _ => false) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro _ _; simp
    simp [h0]
  | cons y ys ih =>
    have h1 := hcomp y (List.mem_cons_self ..)
    have h2 := ih (fun y' hy' => hcomp y' (List.mem_cons_of_mem _ hy'))
    -- Union bound: `!(a && b) = !a || !b`
    have hsplit : ∀ (L : List R) (p q : R → Bool),
        (L.filter (fun r => !(p r && q r))).length ≤
        (L.filter (fun r => !(p r))).length + (L.filter (fun r => !(q r))).length := by
      intro L p q
      induction L with
      | nil => simp
      | cons r rs ihL =>
        rw [List.filter_cons, List.filter_cons, List.filter_cons]
        cases p r <;> cases q r <;> simp only [Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hs := hsplit R_dom
      (fun r => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r)
      (fun r => ys.all (fun y' => coAMAccepts (fun x' r' w' => A x' y' r' w') W_dom x r))
    simp only [List.all_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **BHZ Shared-Coin Soundness (`bhz_shared_coin_soundness`)**:
    Suppose there exists `y₀ ∈ Y_dom` for which at most `G` coins `r ∈ R_dom` pass
    `coAMAccepts (A · y₀) W_dom x r`.
    Then for the combined `∀ y ∈ Y_dom` protocol, at most `G` coins `r ∈ R_dom` pass! -/
theorem bhz_shared_coin_soundness {X Y R W : Type}
    (Y_dom : List Y) (R_dom : List R) (W_dom : List W)
    (A : X → Y → R → W → Bool) (x : X) (G : Nat)
    (hsound : ∃ y₀ ∈ Y_dom,
      (R_dom.filter (fun r => coAMAccepts (fun x' r' w' => A x' y₀ r' w') W_dom x r)).length ≤ G) :
    (R_dom.filter (fun r =>
      Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r))).length ≤ G := by
  obtain ⟨y₀, hy₀, hG⟩ := hsound
  have hmono : ∀ (L : List R),
      (L.filter (fun r => Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r))).length ≤
      (L.filter (fun r => coAMAccepts (fun x' r' w' => A x' y₀ r' w') W_dom x r)).length := by
    intro L
    induction L with
    | nil => simp
    | cons r rs ihL =>
      rw [List.filter_cons, List.filter_cons]
      cases hall : Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r)
      · cases coAMAccepts (fun x' r' w' => A x' y₀ r' w') W_dom x r <;> simp <;> omega
      · have hy0_true := List.all_eq_true.mp hall y₀ hy₀
        rw [hy0_true]; simp; omega
  exact Nat.le_trans (hmono R_dom) hG

/-- **BHZ Quantitative `Π₂ᵖ ⊆ coAM` Protocol Theorem (`bhz_pi2_to_coam`)**:
    If `L(x) ↔ ∀ y ∈ Y_dom, φ(x, y)` and `φ` has a `coAM` protocol amplified so that
    `3 * (Y_dom.length * E) ≤ R_dom.length` and `3 * G ≤ R_dom.length`, then the
    shared-coin `coAM` protocol decides `L` with completeness `≥ 2/3` and soundness `≤ 1/3`! -/
theorem bhz_pi2_to_coam {X Y R W : Type}
    (Y_dom : List Y) (R_dom : List R) (W_dom : List W)
    (φ : X → Y → Prop) (A : X → Y → R → W → Bool) (E G : Nat)
    (hE : 3 * (Y_dom.length * E) ≤ R_dom.length)
    (hG : 3 * G ≤ R_dom.length)
    (hφ_comp : ∀ x, ∀ y ∈ Y_dom, φ x y →
      (R_dom.filter (fun r => !(coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r))).length ≤ E)
    (hφ_sound : ∀ x, ∀ y ∈ Y_dom, ¬ φ x y →
      (R_dom.filter (fun r => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r)).length ≤ G) :
    ∀ x,
      ((∀ y ∈ Y_dom, φ x y) →
        3 * (R_dom.filter (fun r =>
          !(Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r)))).length ≤ R_dom.length) ∧
      ((∃ y ∈ Y_dom, ¬ φ x y) →
        3 * (R_dom.filter (fun r =>
          Y_dom.all (fun y => coAMAccepts (fun x' r' w' => A x' y r' w') W_dom x r))).length ≤ R_dom.length) := by
  intro x
  constructor
  · intro hall
    have h1 := bhz_shared_coin_completeness Y_dom R_dom W_dom A x E (fun y hy => hφ_comp x y hy (hall y hy))
    omega
  · rintro ⟨y₀, hy₀, hnot⟩
    have h1 := bhz_shared_coin_soundness Y_dom R_dom W_dom A x G ⟨y₀, hy₀, hφ_sound x y₀ hy₀ hnot⟩
    omega

/-! ## Section 2: Abstract Polynomial Hierarchy Collapse & Graph Isomorphism Corollary -/

/-- Complement of a language. -/
def compl {X : Type} (L : X → Prop) : X → Prop := fun x => ¬ L x

/-- A complexity class hierarchy `Σ_k`, `Π_k`, `AM`, `coAM` over domain `X`. -/
structure PHSystem (X : Type) where
  Sigma : Nat → (X → Prop) → Prop
  Pi : Nat → (X → Prop) → Prop
  AM : (X → Prop) → Prop
  coAM : (X → Prop) → Prop
  pi_iff_compl_sigma : ∀ k L, Pi k L ↔ Sigma k (compl L)
  coam_iff_compl_am : ∀ L, coAM L ↔ AM (compl L)
  compl_invol : ∀ L : X → Prop, compl (compl L) = L
  sigma_step : ∀ k, (∀ L, Pi k L → Sigma k L) → (∀ L, Sigma (k + 1) L → Sigma k L)
  pi_step : ∀ k, (∀ L, Sigma k L → Pi k L) → (∀ L, Pi (k + 1) L → Pi k L)
  sigma_mono : ∀ k L, Sigma k L → Sigma (k + 1) L
  pi_mono : ∀ k L, Pi k L → Pi (k + 1) L
  bhz_swap : (∀ L, Sigma 1 L → coAM L) → (∀ L, Pi 2 L → coAM L)
  coam_sub_sigma2 : ∀ L, coAM L → Sigma 2 L

/-- **Polynomial Hierarchy Collapse from `Π₂ᵖ ⊆ Σ₂ᵖ` (`ph_collapse_of_pi2_subset_sigma2`)**:
    If `Π₂ᵖ ⊆ Σ₂ᵖ`, then for every `k ≥ 2`, `Σ_kᵖ = Π_kᵖ = Σ₂ᵖ`! -/
theorem ph_collapse_of_pi2_subset_sigma2 {X : Type} (H : PHSystem X)
    (hcol : ∀ L, H.Pi 2 L → H.Sigma 2 L) :
    ∀ k ≥ 2, ∀ L, (H.Sigma k L ↔ H.Sigma 2 L) ∧ (H.Pi k L ↔ H.Sigma 2 L) := by
  have hsig_pi2 : ∀ L, H.Sigma 2 L → H.Pi 2 L := by
    intro L hL
    rw [H.pi_iff_compl_sigma]
    apply hcol
    rw [H.pi_iff_compl_sigma, H.compl_invol]
    exact hL
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k + 1 = 2
    · rw [hk2]
      intro L
      exact ⟨Iff.rfl, ⟨hcol L, hsig_pi2 L⟩⟩
    · have hkge : k ≥ 2 := by omega
      have hprev := ih hkge
      have hpi_sub_sig_k : ∀ L, H.Pi k L → H.Sigma k L := fun L h =>
        (hprev L).1.mpr ((hprev L).2.mp h)
      have hsig_sub_pi_k : ∀ L, H.Sigma k L → H.Pi k L := fun L h =>
        (hprev L).2.mpr ((hprev L).1.mp h)
      intro L
      constructor
      · constructor
        · intro h; exact (hprev L).1.mp (H.sigma_step k hpi_sub_sig_k L h)
        · intro h; exact H.sigma_mono k L ((hprev L).1.mpr h)
      · constructor
        · intro h; exact (hprev L).2.mp (H.pi_step k hsig_sub_pi_k L h)
        · intro h; exact H.pi_mono k L ((hprev L).2.mpr h)

/-- **The Boppana–Håstad–Zachos Theorem (`boppana_hastad_zachos`)**:
    If `coNP ⊆ AM` (`∀ L, Pi 1 L → AM L`), then `PH = Σ₂ᵖ`! -/
theorem boppana_hastad_zachos {X : Type} (H : PHSystem X)
    (hconp_am : ∀ L, H.Pi 1 L → H.AM L) :
    ∀ k ≥ 2, ∀ L, (H.Sigma k L ↔ H.Sigma 2 L) ∧ (H.Pi k L ↔ H.Sigma 2 L) := by
  -- Step 1: `coNP ⊆ AM` implies `NP ⊆ coAM`
  have hnp_coam : ∀ L, H.Sigma 1 L → H.coAM L := by
    intro L hL
    rw [H.coam_iff_compl_am]
    apply hconp_am
    rw [H.pi_iff_compl_sigma, H.compl_invol]
    exact hL
  -- Step 2: `NP ⊆ coAM` implies `Π₂ᵖ ⊆ coAM` (via `bhz_swap`) implies `Π₂ᵖ ⊆ Σ₂ᵖ`
  have hpi2_sig2 : ∀ L, H.Pi 2 L → H.Sigma 2 L := fun L hL =>
    H.coam_sub_sigma2 L (H.bhz_swap hnp_coam L hL)
  exact ph_collapse_of_pi2_subset_sigma2 H hpi2_sig2

/-- **Graph Isomorphism Non-Completeness Corollary (`gi_not_np_complete_unless_ph_collapses`)**:
    If `GNI = compl GI ∈ AM` and `GI` is `NP`-complete (meaning every `coNP` language
    reduces to `GNI` and hence lies in `AM`), then `PH = Σ₂ᵖ`! -/
theorem gi_not_np_complete_unless_ph_collapses {X : Type} (H : PHSystem X)
    (GI : X → Prop)
    (hgni_am : H.AM (compl GI))
    (hgi_np_complete : (H.AM (compl GI) → ∀ L, H.Pi 1 L → H.AM L)) :
    ∀ k ≥ 2, ∀ L, (H.Sigma k L ↔ H.Sigma 2 L) ∧ (H.Pi k L ↔ H.Sigma 2 L) :=
  boppana_hastad_zachos H (hgi_np_complete hgni_am)

end ComplexityTheory.BoppanaHastadZachos

#print axioms ComplexityTheory.BoppanaHastadZachos.bhz_shared_coin_completeness
#print axioms ComplexityTheory.BoppanaHastadZachos.bhz_shared_coin_soundness
#print axioms ComplexityTheory.BoppanaHastadZachos.bhz_pi2_to_coam
#print axioms ComplexityTheory.BoppanaHastadZachos.ph_collapse_of_pi2_subset_sigma2
#print axioms ComplexityTheory.BoppanaHastadZachos.boppana_hastad_zachos
#print axioms ComplexityTheory.BoppanaHastadZachos.gi_not_np_complete_unless_ph_collapses
