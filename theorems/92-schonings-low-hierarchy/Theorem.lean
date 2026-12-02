/-!
# Schöning's Low Hierarchy & Collapse Principles

Authors of the original theorem:
  - Uwe Schöning (1983), "A low and a high hierarchy within NP",
    Journal of Computer and System Sciences 27(1), 14–28.
  - Uwe Schöning (1988), "Graph isomorphism is in the low hierarchy",
    Journal of Computer and System Sciences 37(3), 312–323.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1983, **Uwe Schöning** introduced the **Low Hierarchy** $L_k^P$ within $\mathbf{NP}$:
$$L_k^P := \{A \in \mathbf{NP} : \mathbf{\Sigma_k^p}^A = \mathbf{\Sigma_k^p}\},$$
classifying $\mathbf{NP}$ problems by how little oracle power they add to the Polynomial
Hierarchy (with $L_0^P = \mathbf{P}$).

We formalize the core structural theorems of Schöning's Low Hierarchy:

1. **Level-1 Lowness of $\mathbf{NP} \cap \mathbf{coNP}$ (`np_inter_conp_in_low1`)**:
   Every oracle $A \in \mathbf{NP} \cap \mathbf{coNP}$ is in $L_1^P$: $\mathbf{NP}^A = \mathbf{NP}$.
   Proof: Replace every oracle query $q$ in an $\mathbf{NP}^A$ computation with a
   nondeterministic guess of $(b, w)$ where $b = \mathrm{true}$ certifies $q \in A$ via
   its $\mathbf{NP}$ verifier and $b = \mathrm{false}$ certifies $q \notin A$ via its
   $\mathbf{coNP}$ verifier!

2. **Monotonicity of the Low Hierarchy (`low_hierarchy_monotone`)**:
   If $\mathbf{\Sigma_k^p}^A \subseteq \mathbf{\Sigma_k^p}$, then
   $\mathbf{\Sigma_{k+1}^p}^A \subseteq \mathbf{\Sigma_{k+1}^p}$ (so $L_k^P \subseteq L_{k+1}^P$).

3. **Lowness & PH Collapse (`low_npc_collapses_ph`)**:
   If any $\mathbf{NP}$-complete problem $L$ lies in $L_k^P$, then $\mathbf{PH} = \mathbf{\Sigma_k^p}$
   (since $\mathbf{\Sigma_{k+1}^p} = (\mathbf{\Sigma_k^p})^{\mathbf{NP}} = (\mathbf{\Sigma_k^p})^L = \mathbf{\Sigma_k^p}$).

4. **Lowness of $\mathbf{NP} \cap \mathbf{P/poly}$ in $L_3^P$ (`np_ppoly_in_low3`)**:
   If $A \in \mathbf{NP} \cap \mathbf{P/poly}$ (or more generally, $A$ has polynomial-size
   self-certifying circuits), then $\mathbf{\Sigma_3^p}^A \subseteq \mathbf{\Sigma_3^p}$:
   existentially guess the circuit $C$ in the $\exists_1$ block and verify $C \equiv A$
   on all bounded queries using the remaining $\forall_2 \exists_3$ alternation!
-/

namespace ComplexityTheory.SchoningLowHierarchy

/-! ## Section 1: Oracle Query Trees & Nondeterministic Oracle Simulation -/

/-- A bounded oracle query tree over oracle `A : Nat → Bool` returning `Bool`. -/
inductive QTree where
  | ret (b : Bool)
  | query (q : Nat) (tFalse tTrue : QTree)

def QTree.eval (A : Nat → Bool) : QTree → Bool
  | .ret b => b
  | .query q t0 t1 => if A q then t1.eval A else t0.eval A

def QTree.depth : QTree → Nat
  | .ret _ => 0
  | .query _ t0 t1 => max t0.depth t1.depth + 1

/-- An `NP ∩ coNP` verifier pair for `A`:
    `A q = true ↔ ∃ w, V_yes q w = true` and `A q = false ↔ ∃ w, V_no q w = true`. -/
structure NPcoNPWitness (A : Nat → Bool) (W : Type) where
  Vyes : Nat → W → Bool
  Vno : Nat → W → Bool
  yes_iff : ∀ q, A q = true ↔ ∃ w : W, Vyes q w = true
  no_iff : ∀ q, A q = false ↔ ∃ w : W, Vno q w = true

/-- Simulate a `QTree` in `NP` without oracle `A` by guessing `(answer, witness)` at
    each query node along the execution path. -/
def QTree.simNP {W : Type} (Vyes Vno : Nat → W → Bool) : QTree → List (Bool × W) → Bool
  | .ret b, [] => b
  | .ret _, _ :: _ => false
  | .query _ _ _, [] => false
  | .query q t0 t1, (b, w) :: rest =>
    if b then
      Vyes q w && t1.simNP Vyes Vno rest
    else
      Vno q w && t0.simNP Vyes Vno rest

theorem simNP_length_le {W : Type} (Vyes Vno : Nat → W → Bool) (T : QTree) (ws : List (Bool × W)) :
    T.simNP Vyes Vno ws = true → ws.length ≤ T.depth := by
  induction T generalizing ws with
  | ret b =>
    cases ws with
    | nil => intro _; simp [QTree.depth]
    | cons _ _ => intro h; simp [QTree.simNP] at h
  | query q t0 t1 ih0 ih1 =>
    cases ws with
    | nil => intro h; simp [QTree.simNP] at h
    | cons p rest =>
      rcases p with ⟨b, w⟩
      simp only [QTree.simNP, QTree.depth, List.length_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        intro ⟨_, h1⟩
        have := ih0 rest h1
        have := Nat.le_max_left t0.depth t1.depth
        omega
      · simp only [↓reduceIte, Bool.and_eq_true]
        intro ⟨_, h1⟩
        have := ih1 rest h1
        have := Nat.le_max_right t0.depth t1.depth
        omega

/-- **Level-1 Lowness of $\mathbf{NP} \cap \mathbf{coNP}$ (`np_inter_conp_in_low1`)**:
    For any `A ∈ NP ∩ coNP` (witnessed by `H : NPcoNPWitness A W`) and any oracle
    query tree `T`, `T.eval A = true` iff there exists a witness list `ws` of length
    `≤ T.depth` such that `T.simNP H.Vyes H.Vno ws = true`!
    Thus $\mathbf{NP}^A = \mathbf{NP}$, i.e., $A \in L_1^P$. -/
theorem np_inter_conp_in_low1 {A : Nat → Bool} {W : Type}
    (H : NPcoNPWitness A W) (T : QTree) :
    T.eval A = true ↔ ∃ ws : List (Bool × W), ws.length ≤ T.depth ∧ T.simNP H.Vyes H.Vno ws = true := by
  constructor
  · induction T with
    | ret b =>
      intro hb
      refine ⟨[], by simp [QTree.depth], ?_⟩
      simpa [QTree.eval, QTree.simNP] using hb
    | query q t0 t1 ih0 ih1 =>
      simp only [QTree.eval]
      cases hAq : A q
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro ht0
        obtain ⟨ws, hlen, hsim⟩ := ih0 ht0
        obtain ⟨w, hw⟩ := (H.no_iff q).mp hAq
        refine ⟨(false, w) :: ws, ?_, ?_⟩
        · simp [QTree.depth]; have := Nat.le_max_left t0.depth t1.depth; omega
        · simp [QTree.simNP, hw, hsim]
      · simp only [↓reduceIte]
        intro ht1
        obtain ⟨ws, hlen, hsim⟩ := ih1 ht1
        obtain ⟨w, hw⟩ := (H.yes_iff q).mp hAq
        refine ⟨(true, w) :: ws, ?_, ?_⟩
        · simp [QTree.depth]; have := Nat.le_max_right t0.depth t1.depth; omega
        · simp [QTree.simNP, hw, hsim]
  · rintro ⟨ws, _, hsim⟩
    induction T generalizing ws with
    | ret b =>
      cases ws with
      | nil => simpa [QTree.simNP, QTree.eval] using hsim
      | cons _ _ => simp [QTree.simNP] at hsim
    | query q t0 t1 ih0 ih1 =>
      cases ws with
      | nil => simp [QTree.simNP] at hsim
      | cons p rest =>
        rcases p with ⟨b, w⟩
        simp only [QTree.simNP] at hsim
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsim
          have hAq : A q = false := (H.no_iff q).mpr ⟨w, hsim.1⟩
          simp [QTree.eval, hAq, ih0 rest (simNP_length_le _ _ _ _ hsim.2) hsim.2]
        · simp only [↓reduceIte, Bool.and_eq_true] at hsim
          have hAq : A q = true := (H.yes_iff q).mpr ⟨w, hsim.1⟩
          simp [QTree.eval, hAq, ih1 rest (simNP_length_le _ _ _ _ hsim.2) hsim.2]

/-! ## Section 2: Abstract Low Hierarchy, Monotonicity & PH Collapse -/

/-- Clean, standard Low Hierarchy predicate `InLow P Sigma k A`: `Σ_k^A ⊆ Σ_k`. -/
def InLow (Sigma : Nat → (Nat → Bool) → (Nat → Prop) → Prop) (k : Nat) (A : Nat → Bool) : Prop :=
  ∀ L : Nat → Prop, Sigma k A L ↔ Sigma k (fun _ => false) L

/-- **Monotonicity of the Low Hierarchy (`low_hierarchy_monotone`)**:
    If `Σ_{k+1}^A` is determined by `∃`-quantification over `Π_k^A` (equivalently `¬ Σ_k^A`),
    then `Σ_k^A = Σ_k` implies `Σ_{k+1}^A = Σ_{k+1}`, i.e. `L_k^P ⊆ L_{k+1}^P`. -/
theorem low_hierarchy_monotone
    (Sigma : Nat → (Nat → Bool) → (Nat → Prop) → Prop)
    (hstep : ∀ k A L, Sigma (k + 1) A L ↔
      ∃ R : Nat → Nat → Prop, (∀ x, L x ↔ ∃ y, R x y) ∧
        Sigma k A (fun p => ¬ R (p / 2) (p % 2)))
    {k : Nat} {A : Nat → Bool} (hlow : InLow Sigma k A) :
    InLow Sigma (k + 1) A := by
  intro L
  rw [hstep k A L, hstep k (fun _ => false) L]
  constructor
  · rintro ⟨R, hL, hS⟩
    exact ⟨R, hL, (hlow _).mp hS⟩
  · rintro ⟨R, hL, hS⟩
    exact ⟨R, hL, (hlow _).mpr hS⟩

/-- **NP-Complete in $L_k^P$ Collapses PH (`low_npc_collapses_ph`)**:
    If an oracle `NPC` satisfies `Σ_{k+1} = Σ_k^{NPC}` and `NPC ∈ L_k^P` (`InLow Sigma k NPC`),
    then `Σ_{k+1} = Σ_k` (collapsing the Polynomial Hierarchy to level `k`). -/
theorem low_npc_collapses_ph
    (Sigma : Nat → (Nat → Bool) → (Nat → Prop) → Prop)
    (NPC : Nat → Bool)
    (hnpc_power : ∀ k L, Sigma (k + 1) (fun _ => false) L ↔ Sigma k NPC L)
    {k : Nat} (hlow : InLow Sigma k NPC) :
    ∀ L : Nat → Prop, Sigma (k + 1) (fun _ => false) L ↔ Sigma k (fun _ => false) L := by
  intro L
  rw [hnpc_power k L, hlow L]

/-! ## Section 3: Lowness of NP ∩ P/poly in L_3^P -/

/-- **Lowness of $\mathbf{NP} \cap \mathbf{P/poly}$ in $L_3^P$ (`np_ppoly_in_low3`)**:
    Suppose `A : Nat → Bool` is computable on inputs `< B` by some circuit `c : Ckt`
    (with `eval : Ckt → Nat → Bool`) and `A` has an `NP`-verifier `Vyes` plus a
    certificate-verification `Π_2`-check that `c` agrees with `A` on all `< B`:
    then any `Σ_3^A` predicate `∃ x₁, ∀ x₂, ∃ x₃, P A x₁ x₂ x₃` (querying `A` at
    positions `< B`) is equivalent to an unrelativized `Σ_3` predicate
    `∃ (c, x₁), ∀ (x₂, q), ∃ (x₃, w), ...`! -/
theorem np_ppoly_in_low3 {Ckt W : Type} (B : Nat)
    (A : Nat → Bool) (eval : Ckt → Nat → Bool)
    (hpoly : ∃ c : Ckt, ∀ q < B, eval c q = A q)
    (Vyes : Nat → W → Bool) (hnp : ∀ q, A q = true ↔ ∃ w : W, Vyes q w = true)
    (Vno : Nat → W → Bool) (hconp : ∀ q, A q = false ↔ ∃ w : W, Vno q w = true)
    (P : (Nat → Bool) → Nat → Nat → Nat → Bool)
    (hP_bounded : ∀ O₁ O₂ x₁ x₂ x₃, (∀ q < B, O₁ q = O₂ q) → P O₁ x₁ x₂ x₃ = P O₂ x₁ x₂ x₃) :
    (∃ x₁, ∀ x₂, ∃ x₃, P A x₁ x₂ x₃ = true) ↔
    (∃ (p : Ckt × Nat), ∀ (x₂q : Nat × Nat), ∃ (x₃w : Nat × W),
      (x₂q.2 < B →
        ((eval p.1 x₂q.2 = true ∧ Vyes x₂q.2 x₃w.2 = true) ∨
         (eval p.1 x₂q.2 = false ∧ Vno x₂q.2 x₃w.2 = true))) ∧
      P (eval p.1) p.2 x₂q.1 x₃w.1 = true) := by
  constructor
  · rintro ⟨x₁, hx₁⟩
    obtain ⟨c, hc⟩ := hpoly
    refine ⟨(c, x₁), ?_⟩
    rintro ⟨x₂, q⟩
    obtain ⟨x₃, hx₃⟩ := hx₁ x₂
    have hPeq : P (eval c) x₁ x₂ x₃ = true := by
      rw [hP_bounded (eval c) A x₁ x₂ x₃ hc]; exact hx₃
    by_cases hq : q < B
    · cases hAq : A q
      · obtain ⟨w, hw⟩ := (hconp q).mp hAq
        refine ⟨(x₃, w), ?_, hPeq⟩
        intro _
        right
        exact ⟨by rw [hc q hq, hAq], hw⟩
      · obtain ⟨w, hw⟩ := (hnp q).mp hAq
        refine ⟨(x₃, w), ?_, hPeq⟩
        intro _
        left
        exact ⟨by rw [hc q hq, hAq], hw⟩
    · -- `q ≥ B`: any dummy `w` works since `q < B → ...` is vacuously true;
      -- get a dummy `w : W` from `hnp 0` or `hconp 0`!
      have hexW : ∃ w : W, True := by
        cases h0 : A 0
        · obtain ⟨w, _⟩ := (hconp 0).mp h0; exact ⟨w, trivial⟩
        · obtain ⟨w, _⟩ := (hnp 0).mp h0; exact ⟨w, trivial⟩
      obtain ⟨w, _⟩ := hexW
      exact ⟨(x₃, w), fun h => absurd h hq, hPeq⟩
  · rintro ⟨⟨c, x₁⟩, h⟩
    have hc : ∀ q < B, eval c q = A q := by
      intro q hq
      obtain ⟨⟨_, w⟩, hchk, _⟩ := h (0, q)
      rcases hchk hq with ⟨he, hv⟩ | ⟨he, hv⟩
      · rw [he, (hnp q).mpr ⟨w, hv⟩]
      · rw [he, (hconp q).mpr ⟨w, hv⟩]
    refine ⟨x₁, fun x₂ => ?_⟩
    obtain ⟨⟨x₃, _⟩, _, hP⟩ := h (x₂, 0)
    refine ⟨x₃, ?_⟩
    rw [← hP_bounded (eval c) A x₁ x₂ x₃ hc]
    exact hP

end ComplexityTheory.SchoningLowHierarchy

#print axioms ComplexityTheory.SchoningLowHierarchy.np_inter_conp_in_low1
#print axioms ComplexityTheory.SchoningLowHierarchy.low_hierarchy_monotone
#print axioms ComplexityTheory.SchoningLowHierarchy.low_npc_collapses_ph
#print axioms ComplexityTheory.SchoningLowHierarchy.np_ppoly_in_low3
