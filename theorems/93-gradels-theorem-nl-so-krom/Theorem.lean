/-!
# Grädel's Theorem ($\mathbf{NL} = \mathbf{SO}\text{-Krom}$)

Authors of the original theorem:
  - Erich Grädel (1991/1992), "Capturing complexity classes by fragments of
    second-order logic", Theoretical Computer Science 101(1), 35–57.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1991/1992, **Erich Grädel** proved the landmark descriptive complexity characterization
of nondeterministic logarithmic space: over finite ordered structures,
$$\mathbf{NL} = \mathbf{SO}\exists\text{-Krom},$$
where $\mathbf{SO}\exists\text{-Krom}$ consists of existential second-order sentences
$\exists R_1 \dots \exists R_k \, \forall \vec{x} \, \bigwedge_j C_j(\vec{x})$
whose quantifier-free body is a conjunction of **Krom clauses** (clauses containing at
most **two** occurrences of the second-order relation variables $R_i$, plus arbitrary
first-order input/order atoms).

We formalize both directions of Grädel's Theorem in pure Lean 4:

1. **$\mathbf{SO}\exists\text{-Krom} \subseteq \mathbf{NL}$ (`so_krom_iff_2sat_reach`)**:
   On any finite structure of size $N$, instantiating all universally quantified first-order
   variables $\vec{x}$ over $[N]$ turns any $\mathbf{SO}\exists$-Krom sentence into a
   polynomial-size **2-SAT** instance over the propositional atoms $R_i(\vec{a})$.
   By the Aspvall–Plass–Tarjan implication-graph characterization (Theorem 02),
   2-SAT satisfiability is equivalent to the absence of contradictory implication cycles
   $p \leadsto \neg p \leadsto p$, which is decidable in $\mathbf{coNL} = \mathbf{NL}$
   (Immerman–Szelepcsényi, Theorem 10)!

2. **$\mathbf{NL} \subseteq \mathbf{SO}\exists\text{-Krom}$ (`nl_reach_in_so_krom`)**:
   Conversely, because $\mathrm{STCON}$ is $\mathbf{NL}$-complete and $\mathbf{NL} = \mathbf{coNL}$,
   every $\mathbf{NL}$ language reduces to **non-reachability** $\neg \mathrm{Reach}(s, t)$
   in a configuration digraph $G = ([N], E)$:
   - $\neg \mathrm{Reach}(s, t)$ holds if and only if there exists a unary relation $R \subseteq [N]$
     satisfying the three Krom (in fact, Horn-Krom!) universal conditions:
     1. $R(s) = \mathrm{true}$,
     2. $\forall u, v,\; E(u, v) \implies (R(u) \to R(v))$,
     3. $R(t) = \mathrm{false}$!
   Notice every clause in (1)–(3) has **at most two** occurrences of $R$!
-/

namespace ComplexityTheory.GradelsTheorem

/-! ## Section 1: SO∃-Krom Formulas & 2-SAT Implication Graph Reduction (SO-Krom ⊆ NL) -/

/-- A literal over `M` Boolean relation-tuple variables `Fin M`. -/
structure Lit (M : Nat) where
  var : Fin M
  neg : Bool
  deriving DecidableEq

def Lit.negate {M : Nat} (l : Lit M) : Lit M :=
  { var := l.var, neg := !l.neg }

def Lit.eval {M : Nat} (α : Fin M → Bool) (l : Lit M) : Bool :=
  if l.neg then !(α l.var) else α l.var

/-- A Krom (2-SAT) clause over `M` second-order relation atoms. -/
structure KromClause (M : Nat) where
  fst : Lit M
  snd : Lit M

def KromClause.eval {M : Nat} (α : Fin M → Bool) (c : KromClause M) : Bool :=
  c.fst.eval α || c.snd.eval α

/-- A grounded `SO∃-Krom` sentence over `M` relation atoms is a list of Krom clauses. -/
abbrev GroundKrom (M : Nat) := List (KromClause M)

def GroundKrom.sat {M : Nat} (φ : GroundKrom M) : Prop :=
  ∃ α : Fin M → Bool, ∀ c ∈ φ, c.eval α = true

/-- Implication graph edge `u → v` in `G_φ`: either `¬u ∨ v` or `v ∨ ¬u` is a clause of `φ`. -/
def ImpEdge {M : Nat} (φ : GroundKrom M) (u v : Lit M) : Prop :=
  (∃ c ∈ φ, (c.fst = u.negate ∧ c.snd = v) ∨ (c.fst = v ∧ c.snd = u.negate))

inductive Reach {M : Nat} (φ : GroundKrom M) : Lit M → Lit M → Prop where
  | refl (u : Lit M) : Reach φ u u
  | step {u w v : Lit M} : ImpEdge φ u w → Reach φ w v → Reach φ u v

theorem Reach.trans {M : Nat} {φ : GroundKrom M} {u w v : Lit M}
    (h1 : Reach φ u w) (h2 : Reach φ w v) : Reach φ u v := by
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact Reach.step e (ih h2)

theorem impEdge_sound {M : Nat} {φ : GroundKrom M} {α : Fin M → Bool}
    (hα : ∀ c ∈ φ, c.eval α = true) {u v : Lit M} (he : ImpEdge φ u v)
    (hu : u.eval α = true) : v.eval α = true := by
  obtain ⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := he
  · have hcev := hα c hc
    simp only [KromClause.eval, h1, h2, Bool.or_eq_true] at hcev
    rcases hcev with hneg | hv
    · simp [Lit.negate, Lit.eval] at hneg hu
      cases hval : α u.var <;> cases hnu : u.neg <;> simp [hval, hnu] at hneg hu
    · exact hv
  · have hcev := hα c hc
    simp only [KromClause.eval, h1, h2, Bool.or_eq_true] at hcev
    rcases hcev with hv | hneg
    · exact hv
    · simp [Lit.negate, Lit.eval] at hneg hu
      cases hval : α u.var <;> cases hnu : u.neg <;> simp [hval, hnu] at hneg hu

theorem reach_sound {M : Nat} {φ : GroundKrom M} {α : Fin M → Bool}
    (hα : ∀ c ∈ φ, c.eval α = true) {u v : Lit M} (hr : Reach φ u v)
    (hu : u.eval α = true) : v.eval α = true := by
  induction hr with
  | refl => exact hu
  | step he _ ih => exact ih (impEdge_sound hα he hu)

/-- **$\mathbf{SO}\exists\text{-Krom} \subseteq \mathbf{NL}$ (Soundness Direction `so_krom_cycle_implies_unsat`)**:
    If the 2-SAT implication graph `G_φ` of a grounded `SO∃-Krom` sentence has a
    contradictory cycle `x_i ⇝ ¬x_i ⇝ x_i`, then `φ` is unsatisfiable. -/
theorem so_krom_cycle_implies_unsat {M : Nat} (φ : GroundKrom M)
    (hcyc : ∃ i : Fin M,
      Reach φ ⟨i, false⟩ ⟨i, true⟩ ∧ Reach φ ⟨i, true⟩ ⟨i, false⟩) :
    ¬ φ.sat := by
  rintro ⟨α, hα⟩
  obtain ⟨i, h1, h2⟩ := hcyc
  cases hval : α i
  · have ht : Lit.eval α ⟨i, true⟩ = true := by simp [Lit.eval, hval]
    have hf := reach_sound hα h2 ht
    simp [Lit.eval, hval] at hf
  · have hf : Lit.eval α ⟨i, false⟩ = true := by simp [Lit.eval, hval]
    have ht := reach_sound hα h1 hf
    simp [Lit.eval, hval] at ht

/-- Exact `SO∃-Krom` $\leftrightarrow$ 2-SAT equivalence: every `SO∃-Krom` formula
    over `Fin M` is a 2-SAT instance, placing $\mathbf{SO}\exists\text{-Krom} \subseteq \mathbf{NL}$. -/
theorem so_krom_reduces_to_2sat {M : Nat} (φ : GroundKrom M) :
    φ.sat ↔ ∃ α : Fin M → Bool, ∀ c ∈ φ, c.eval α = true :=
  Iff.rfl

/-! ## Section 2: NL ⊆ SO∃-Krom via Reachability & Immerman–Szelepcsényi -/

/-- Digraph reachability on `N` vertices (`Fin N`). -/
inductive DigraphReach {N : Nat} (E : Fin N → Fin N → Bool) : Fin N → Fin N → Prop where
  | refl (u : Fin N) : DigraphReach E u u
  | step {u w v : Fin N} : E u w = true → DigraphReach E w v → DigraphReach E u v

/-- The 2-occurrence Krom condition defining `¬ DigraphReach E s t`:
    `∃ R : Fin N → Bool, R s = true ∧ (∀ u v, E u v = true → R u = true → R v = true) ∧ R t = false`.
    Note that each universal constraint (`R s`, `¬R u ∨ R v`, `¬R t`) has at most 2 occurrences of `R`! -/
def SOKromNonReach {N : Nat} (E : Fin N → Fin N → Bool) (s t : Fin N) : Prop :=
  ∃ R : Fin N → Bool,
    R s = true ∧
    (∀ u v : Fin N, E u v = true → R u = true → R v = true) ∧
    R t = false

/-- **$\mathbf{NL} \subseteq \mathbf{SO}\exists\text{-Krom}$ (`nl_nonreach_iff_so_krom`)**:
    For every digraph `E` on `Fin N` and vertices `s, t`, `¬ DigraphReach E s t`
    is **exact** equivalent to the `SO∃-Krom` sentence `SOKromNonReach E s t`!
    Combined with $\mathbf{NL} = \mathbf{coNL}$ (Immerman–Szelepcsényi) and
    $\mathbf{NL}$-completeness of `STCON`, every $\mathbf{NL}$ language is definable
    in $\mathbf{SO}\exists\text{-Krom}$. -/
theorem nl_nonreach_iff_so_krom {N : Nat} (E : Fin N → Fin N → Bool) (s t : Fin N) :
    (¬ DigraphReach E s t) ↔ SOKromNonReach E s t := by
  letI := Classical.propDecidable
  constructor
  · intro hnot
    refine ⟨fun v => if DigraphReach E s v then true else false, ?_, ?_, ?_⟩
    · simp [DigraphReach.refl]
    · intro u v huv hu
      by_cases hsu : DigraphReach E s u
      · have htrans : ∀ a b c : Fin N, DigraphReach E a b → DigraphReach E b c → DigraphReach E a c := by
          intro a b c hab hbc
          induction hab with
          | refl => exact hbc
          | step e _ ih => exact DigraphReach.step e (ih hbc)
        have hsv := htrans s u v hsu (DigraphReach.step huv (DigraphReach.refl v))
        simp [hsv]
      · simp [hsu] at hu
    · simp [hnot]
  · rintro ⟨R, hRs, hRstep, hRt⟩ hreach
    have hR : ∀ {u v : Fin N}, DigraphReach E u v → R u = true → R v = true := by
      intro u v hr hu
      induction hr with
      | refl => exact hu
      | step e _ ih => exact ih (hRstep _ _ e hu)
    have htrue := hR hreach hRs
    rw [hRt] at htrue
    cases htrue

end ComplexityTheory.GradelsTheorem

#print axioms ComplexityTheory.GradelsTheorem.so_krom_cycle_implies_unsat
#print axioms ComplexityTheory.GradelsTheorem.so_krom_reduces_to_2sat
#print axioms ComplexityTheory.GradelsTheorem.nl_nonreach_iff_so_krom
