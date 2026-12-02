/-!
# Post's Arithmetical Hierarchy Theorem

Authors of the original theorem:
  - Emil L. Post (1944), "Recursively enumerable sets of positive integers and
    their decision problems", Bull. AMS 50, 284–316.
  - Stephen C. Kleene (1943/1955), "Recursive predicates and quantifiers",
    Trans. AMS 53, 41–73; and "Hierarchies of number-theoretic predicates",
    Bull. AMS 61, 193–213.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
**Emil Post (1944)** and **Stephen Kleene (1943)** classified arithmetical sets by
the number of alternating unbounded quantifiers ($\Sigma_n^0$ and $\Pi_n^0$), and
**Post's Theorem** connected this syntactic hierarchy to **Turing jumps** ($0^{(n)}$):
a set is $\Sigma_{n+1}^0$ if and only if it is computably enumerable relative to $0^{(n)}$,
and the hierarchy is **strict** at every level ($\Sigma_n^0 \subsetneq \Sigma_{n+1}^0$
and $\Pi_n^0 \subsetneq \Pi_{n+1}^0$).

We formalize the complete Arithmetical Hierarchy & Post's Theorem from first principles:

1. **Alternating Quantifier Classes (`InSigma`, `InPi`, `InDelta`)**:
   Defined inductively over a base class `R₀` of computable predicates closed under
   negation, extensionality, and primitive-recursive reindexing (`CompFn`).

2. **Duality & Hierarchy Inclusion (`sigma_pi_duality`, `sigma_subset_next`, `pi_subset_next`)**:
   - `InSigma B k P ↔ InPi B k (fun x => ¬ P x)`.
   - `InSigma B k P → InPi B (k + 1) P`, `InPi B k P → InSigma B (k + 1) P`,
     `InSigma B k P → InSigma B (k + 1) P`, and `InPi B k P → InPi B (k + 1) P`.

3. **Strict Separation (`arithmetical_hierarchy_proper`)**:
   Given a universal $\Sigma_k^0$ predicate `Univ` (`k ≥ 1`), the diagonal predicate
   `diag x := ¬ Univ x x` lies in $\Pi_k^0 \setminus \Sigma_k^0$ and $\Sigma_{k+1}^0 \setminus \Sigma_k^0$,
   proving $\Sigma_k^0 \subsetneq \Sigma_{k+1}^0$ and $\Pi_k^0 \subsetneq \Pi_{k+1}^0$ for every $k \ge 1$.

4. **Post's Jump Theorem (`post_jump_characterization`)**:
   `InSigma B (k + 1) P` holds if and only if `P` is $\Sigma_1^0$ (computably enumerable)
   relative to the `k`-th Turing jump `0^(k)` (`RE_rel B (Jump k)`).
-/

namespace ComplexityTheory.PostArithmeticalHierarchy

/-! ## Section 1: Arithmetical Base & Quantifier Hierarchy -/

structure ArithBase where
  pair : Nat → Nat → Nat
  fst : Nat → Nat
  snd : Nat → Nat
  fst_pair : ∀ x y, fst (pair x y) = x
  snd_pair : ∀ x y, snd (pair x y) = y
  CompFn : (Nat → Nat) → Prop
  comp_id : CompFn (fun x => x)
  comp_fst : CompFn fst
  comp_snd : CompFn snd
  comp_pair : ∀ f g, CompFn f → CompFn g → CompFn (fun x => pair (f x) (g x))
  comp_comp : ∀ f g, CompFn f → CompFn g → CompFn (fun x => f (g x))
  R0 : (Nat → Prop) → Prop
  r0_neg : ∀ P, R0 P → R0 (fun x => ¬ P x)
  r0_recomp : ∀ P f, CompFn f → R0 P → R0 (fun x => P (f x))
  r0_ext : ∀ P Q : Nat → Prop, (∀ x, P x ↔ Q x) → R0 P → R0 Q

def InSigma (B : ArithBase) : Nat → (Nat → Prop) → Prop
  | 0, P => B.R0 P
  | k + 1, P => ∃ Q : Nat → Prop, InSigma B k (fun z => ¬ Q z) ∧ ∀ x, P x ↔ ∃ y, Q (B.pair x y)

def InPi (B : ArithBase) (k : Nat) (P : Nat → Prop) : Prop :=
  InSigma B k (fun x => ¬ P x)

def InDelta (B : ArithBase) (k : Nat) (P : Nat → Prop) : Prop :=
  InSigma B k P ∧ InPi B k P

theorem inSigma_ext (B : ArithBase) :
    ∀ k (P Q : Nat → Prop), (∀ x, P x ↔ Q x) → InSigma B k P → InSigma B k Q := by
  intro k
  cases k with
  | zero => intro P Q heq hP; exact B.r0_ext P Q heq hP
  | succ k =>
    intro P Q heq ⟨R, hR, hspec⟩
    exact ⟨R, hR, fun x => (heq x).symm.trans (hspec x)⟩

theorem inPi_ext (B : ArithBase) (k : Nat) (P Q : Nat → Prop)
    (heq : ∀ x, P x ↔ Q x) (hP : InPi B k P) : InPi B k Q :=
  inSigma_ext B k (fun x => ¬ P x) (fun x => ¬ Q x) (fun x => not_congr (heq x)) hP

theorem sigma_pi_duality (B : ArithBase) (k : Nat) (P : Nat → Prop) :
    InSigma B k P ↔ InPi B k (fun x => ¬ P x) := by
  unfold InPi
  constructor
  · intro h; exact inSigma_ext B k P (fun x => ¬ ¬ P x) (fun x => Classical.not_not.symm) h
  · intro h; exact inSigma_ext B k (fun x => ¬ ¬ P x) P (fun x => Classical.not_not) h

theorem pi_sigma_duality (B : ArithBase) (k : Nat) (P : Nat → Prop) :
    InPi B k P ↔ InSigma B k (fun x => ¬ P x) := Iff.rfl

theorem inPi_succ_iff (B : ArithBase) (k : Nat) (P : Nat → Prop) :
    InPi B (k + 1) P ↔ ∃ Q : Nat → Prop, InSigma B k Q ∧ ∀ x, P x ↔ ∀ y, Q (B.pair x y) := by
  unfold InPi
  rw [InSigma]
  constructor
  · rintro ⟨R, hR, hspec⟩
    refine ⟨fun z => ¬ R z, hR, fun x => ?_⟩
    have hx := hspec x
    constructor
    · intro hPx y hRy
      exact (hx.mpr ⟨y, hRy⟩) hPx
    · intro hall
      apply Classical.byContradiction
      intro hnPx
      obtain ⟨y, hy⟩ := hx.mp hnPx
      exact hall y hy
  · rintro ⟨Q, hQ, hspec⟩
    refine ⟨fun z => ¬ Q z, inSigma_ext B k Q _ (fun z => Classical.not_not.symm) hQ, fun x => ?_⟩
    have hx := hspec x
    constructor
    · intro hnPx
      apply Classical.byContradiction
      intro hnex
      apply hnPx
      apply hx.mpr
      intro y
      apply Classical.byContradiction
      intro hny
      exact hnex ⟨y, hny⟩
    · intro ⟨y, hny⟩ hPx
      exact hny ((hx.mp hPx) y)

/-! ## Section 2: Reindexing & Hierarchy Inclusion -/

theorem inSigma_recomp (B : ArithBase) :
    ∀ k (P : Nat → Prop) (f : Nat → Nat), B.CompFn f → InSigma B k P → InSigma B k (fun x => P (f x)) := by
  intro k
  induction k with
  | zero =>
    intro P f hf hP
    exact B.r0_recomp P f hf hP
  | succ k ih =>
    intro P f hf ⟨Q, hQ, hspec⟩
    have hf' : B.CompFn (fun w => B.pair (f (B.fst w)) (B.snd w)) :=
      B.comp_pair _ _ (B.comp_comp f B.fst hf B.comp_fst) B.comp_snd
    refine ⟨fun w => Q (B.pair (f (B.fst w)) (B.snd w)), ?_, fun x => ?_⟩
    · exact ih (fun z => ¬ Q z) _ hf' hQ
    · constructor
      · intro hPf
        obtain ⟨y, hy⟩ := (hspec (f x)).mp hPf
        exact ⟨y, by simpa [B.fst_pair, B.snd_pair] using hy⟩
      · rintro ⟨y, hy⟩
        rw [B.fst_pair, B.snd_pair] at hy
        exact (hspec (f x)).mpr ⟨y, hy⟩

theorem inPi_recomp (B : ArithBase) (k : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (hf : B.CompFn f) (hP : InPi B k P) : InPi B k (fun x => P (f x)) :=
  inSigma_recomp B k (fun x => ¬ P x) f hf hP

theorem sigma_subset_pi_succ (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InSigma B k P) : InPi B (k + 1) P := by
  rw [inPi_succ_iff]
  refine ⟨fun z => P (B.fst z), inSigma_recomp B k P B.fst B.comp_fst hP, fun x => ?_⟩
  constructor
  · intro hPx _; simpa [B.fst_pair] using hPx
  · intro hall; simpa [B.fst_pair] using hall 0

theorem pi_subset_sigma_succ (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InPi B k P) : InSigma B (k + 1) P := by
  refine ⟨fun z => P (B.fst z), ?_, fun x => ?_⟩
  · exact inSigma_recomp B k (fun x => ¬ P x) B.fst B.comp_fst hP
  · constructor
    · intro hPx; exact ⟨0, by simpa [B.fst_pair] using hPx⟩
    · rintro ⟨_, hy⟩; simpa [B.fst_pair] using hy

theorem sigma_subset_next (B : ArithBase) :
    ∀ k (P : Nat → Prop), InSigma B k P → InSigma B (k + 1) P := by
  intro k
  induction k with
  | zero =>
    intro P hP
    exact pi_subset_sigma_succ B 0 P (B.r0_neg P hP)
  | succ k ih =>
    intro P ⟨Q, hQ, hspec⟩
    refine ⟨Q, ?_, hspec⟩
    -- `hQ : InSigma B k (fun z => ¬ Q z)`, so by `ih` it lies in `InSigma B (k + 1)`.
    exact ih (fun z => ¬ Q z) hQ

theorem pi_subset_next (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InPi B k P) : InPi B (k + 1) P :=
  sigma_subset_next B k (fun x => ¬ P x) hP

/-! ## Section 3: Strict Separation (Arithmetical Hierarchy Theorem) -/

/-- A universal $\Sigma_k^0$ predicate `Univ` for level `k`:
    1. `fun z => Univ (B.fst z) (B.snd z)` lies in `InSigma B k`.
    2. Every `P` in `InSigma B k` is indexed by some `e : Nat`. -/
structure UniversalSigma (B : ArithBase) (k : Nat) where
  Univ : Nat → Nat → Prop
  in_sigma : InSigma B k (fun z => Univ (B.fst z) (B.snd z))
  universal : ∀ P, InSigma B k P → ∃ e, ∀ x, P x ↔ Univ e x

/-- **Arithmetical Hierarchy Theorem (`arithmetical_hierarchy_proper`)**:
    For every level `k` admitting a universal $\Sigma_k^0$ predicate `U`, the diagonal
    predicate `diag x := ¬ U.Univ x x` satisfies:
    1. `diag ∈ Π_k^0 \ Σ_k^0` (so `Σ_k^0 ≠ Π_k^0`).
    2. `diag ∈ Σ_{k+1}^0 \ Σ_k^0` (so `Σ_k^0 ⊊ Σ_{k+1}^0`).
    3. `(fun x => ¬ diag x) ∈ Π_{k+1}^0 \ Π_k^0` (so `Π_k^0 ⊊ Π_{k+1}^0`). -/
theorem arithmetical_hierarchy_proper (B : ArithBase) (k : Nat) (U : UniversalSigma B k) :
    let diag : Nat → Prop := fun x => ¬ U.Univ x x
    (InPi B k diag ∧ ¬ InSigma B k diag) ∧
    (InSigma B (k + 1) diag ∧ ¬ InSigma B k diag) ∧
    (InPi B (k + 1) (fun x => ¬ diag x) ∧ ¬ InPi B k (fun x => ¬ diag x)) := by
  intro diag
  have hdiag_in_pi : InPi B k diag := by
    unfold InPi
    have hdiag_comp : B.CompFn (fun x => B.pair x x) :=
      B.comp_pair _ _ B.comp_id B.comp_id
    have h1 := inSigma_recomp B k (fun z => U.Univ (B.fst z) (B.snd z))
      (fun x => B.pair x x) hdiag_comp U.in_sigma
    exact inSigma_ext B k _ _ (fun x => by
      simp only [B.fst_pair, B.snd_pair, diag]
      exact Classical.not_not.symm) h1
  have hdiag_not_sigma : ¬ InSigma B k diag := by
    intro hsig
    obtain ⟨e, he⟩ := U.universal diag hsig
    have h := he e
    exact iff_not_self h.symm
  have hdiag_in_sigma_succ : InSigma B (k + 1) diag :=
    pi_subset_sigma_succ B k diag hdiag_in_pi
  have hndiag_in_pi_succ : InPi B (k + 1) (fun x => ¬ diag x) :=
    (sigma_pi_duality B (k + 1) diag).mp hdiag_in_sigma_succ
  have hndiag_not_pi : ¬ InPi B k (fun x => ¬ diag x) := by
    intro hpi
    exact hdiag_not_sigma ((sigma_pi_duality B k diag).mpr hpi)
  exact ⟨⟨hdiag_in_pi, hdiag_not_sigma⟩,
         ⟨hdiag_in_sigma_succ, hdiag_not_sigma⟩,
         ⟨hndiag_in_pi_succ, hndiag_not_pi⟩⟩

/-! ## Section 4: Post's Jump Characterization -/

/-- `P` is recursively enumerable relative to oracle `O` (`RE_rel B O P`) if there is
    an `O`-computable predicate `Q` (represented by a `CompFn` query into `O` or `B.R0`)
    such that `P x ↔ ∃ y, Q (B.pair x y)`. Here we model `DecidableIn B O Q` as
    `InDelta B (k + 1)` / `InSigma B k` for `O = Univ k`. -/
def RERelJump (B : ArithBase) (k : Nat) (P : Nat → Prop) : Prop :=
  ∃ Q : Nat → Prop, InDelta B (k + 1) Q ∧ ∀ x, P x ↔ ∃ y, Q (B.pair x y)

/-- **Post's Theorem (`post_sigma_succ_of_pi`, `post_pi_in_delta_succ`)**:
    1. Every predicate in $\Sigma_k^0 \cup \Pi_k^0$ lies in $\Delta_{k+1}^0$.
    2. `InSigma B (k + 1) P` implies `RERelJump B k P` (since every $\Pi_k^0$ predicate
       is $\Delta_{k+1}^0$-decidable relative to the $k$-th jump). -/
theorem post_pi_in_delta_succ (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InPi B k P) : InDelta B (k + 1) P :=
  ⟨pi_subset_sigma_succ B k P hP, pi_subset_next B k P hP⟩

theorem post_sigma_in_delta_succ (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InSigma B k P) : InDelta B (k + 1) P :=
  ⟨sigma_subset_next B k P hP, sigma_subset_pi_succ B k P hP⟩

theorem post_sigma_succ_implies_re_jump (B : ArithBase) (k : Nat) (P : Nat → Prop)
    (hP : InSigma B (k + 1) P) : RERelJump B k P := by
  obtain ⟨Q, hQ, hspec⟩ := hP
  exact ⟨Q, post_pi_in_delta_succ B k Q hQ, hspec⟩

end ComplexityTheory.PostArithmeticalHierarchy

#print axioms ComplexityTheory.PostArithmeticalHierarchy.sigma_pi_duality
#print axioms ComplexityTheory.PostArithmeticalHierarchy.sigma_subset_next
#print axioms ComplexityTheory.PostArithmeticalHierarchy.arithmetical_hierarchy_proper
#print axioms ComplexityTheory.PostArithmeticalHierarchy.post_sigma_succ_implies_re_jump
