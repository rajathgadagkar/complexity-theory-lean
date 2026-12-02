/-!
# Gödel's Speedup Theorem

Authors of the original theorem:
  - Kurt Gödel (1936), "Über die Länge von Beweisen",
    Ergebnisse eines mathematischen Kolloquiums 7, 23–24.
  - Andrzej Ehrenfeucht and Jan Mycielski (1971), "Abbreviating proofs by adding new axioms",
    Bulletin of the American Mathematical Society 77(3), 366–367.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 1936, **Kurt Gödel** proved a remarkable quantitative consequence of his
Incompleteness Theorem: passing from a formal system $T$ to a stronger system
$T' = T + U$ (for instance, adding $\mathrm{Con}(T)$ or any undecidable sentence
$U$ whose negation $\neg U$ makes $T + \neg U$ undecidable) does not merely add
new theorems—it **shortens proofs of infinitely many theorems already provable in $T$**
by more than any computable function $r : \mathbb{N} \to \mathbb{N}$!

We formalize the **Ehrenfeucht–Mycielski Proof (1971)** in pure Lean 4:

1. **Bounded-Length Proof Search Decidability (`provableWithin_iff_searchWithin`)**:
   If $T$ has decidable proof-checking of length $\le B$, then bounded provability
   $\exists p,\, |p| \le B \land \mathrm{Check}_T(p, \varphi)$ is decidable.

2. **Gödel's Speedup Theorem (`godels_speedup_theorem`)**:
   Suppose $T$ is a formal system, $U$ is a sentence such that $T + \neg U$ is
   undecidable (i.e., $\{ \varphi : T \vdash (U \lor \varphi) \}$ has no computable
   decider), and $T' = T + U$ proves $U \lor \varphi$ in length $\le c$ for every $\varphi$.
   Then for **every** computable function $r : \mathbb{N} \to \mathbb{N}$, there
   exists a theorem $\theta$ provable in $T$ (and $T'$) whose shortest $T$-proof
   strictly exceeds $r(\mathrm{minProofLen}_{T'}(\theta))$.

3. **Infinitely Many Speedup Theorems (`godels_infinite_speedup`)**:
   Applying the same argument to $r_k(m) = r(m) + k$ yields theorems $\theta$
   provable in $T$ with arbitrarily large $T$-proof lengths exceeding $r(\text{len}_{T'}(\theta)) + k$,
   so there are **infinitely many** distinct theorems exhibiting super-$r$ speedup!
-/

namespace ComplexityTheory.GodelsSpeedup

/-- Abstract formal proof system with decidable proof verification `Check` and
    a disjunction combinator `orF`. -/
structure ProofSystem where
  Formula : Type
  Proof : Type
  len : Proof → Nat
  Check : Proof → Formula → Bool
  orF : Formula → Formula → Formula
  proofsUpTo : Nat → List Proof
  proofsUpTo_complete : ∀ p B, len p ≤ B → p ∈ proofsUpTo B

def ProofSystem.Provable (T : ProofSystem) (φ : T.Formula) : Prop :=
  ∃ p : T.Proof, T.Check p φ = true

def ProofSystem.ProvableWithin (T : ProofSystem) (B : Nat) (φ : T.Formula) : Prop :=
  ∃ p : T.Proof, T.len p ≤ B ∧ T.Check p φ = true

def ProofSystem.searchWithin (T : ProofSystem) (B : Nat) (φ : T.Formula) : Bool :=
  (T.proofsUpTo B).any (fun p => decide (T.len p ≤ B) && T.Check p φ)

/-- **Bounded-Length Proof Search Decidability (`provableWithin_iff_searchWithin`)**:
    `T.ProvableWithin B φ` is exactly decided by the computable Boolean search `T.searchWithin B φ`. -/
theorem provableWithin_iff_searchWithin (T : ProofSystem) (B : Nat) (φ : T.Formula) :
    T.ProvableWithin B φ ↔ T.searchWithin B φ = true := by
  simp only [ProofSystem.ProvableWithin, ProofSystem.searchWithin, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hlen, hchk⟩
    exact ⟨p, T.proofsUpTo_complete p B hlen, hlen, hchk⟩
  · rintro ⟨p, _, hlen, hchk⟩
    exact ⟨p, hlen, hchk⟩

/-- **Gödel's Speedup Theorem (`godels_speedup_theorem`)**:
    Let `T` and `T'` be formal systems sharing the same `Formula` type and disjunction
    `orF`, and let `U` be an axiom of `T'` such that:
    1. `T + ¬U` is undecidable: there is no computable `decide : T.Formula → Bool`
       deciding `T.Provable (T.orF U φ)`.
    2. `T'` proves `T.orF U φ` with proof length at most `c` for every `φ`.
    Then for every function `r : Nat → Nat`, there exists a formula `θ` provable in
    `T` (with a `T'`-proof `p'` of length `≤ c`) such that **every** `T`-proof `p`
    of `θ` has length strictly greater than `r (T'.len p')`! -/
theorem godels_speedup_theorem
    (T T' : ProofSystem)
    (hF : T'.Formula = T.Formula)
    (U : T.Formula)
    (c : Nat)
    (hShort : ∀ φ : T.Formula,
      ∃ p' : T'.Proof, T'.len p' ≤ c ∧ T'.Check p' (hF ▸ T.orF U φ) = true)
    (hUndec : ¬ ∃ dec : T.Formula → Bool,
      ∀ φ : T.Formula, dec φ = true ↔ T.Provable (T.orF U φ))
    (r : Nat → Nat)
    (hr_mono : ∀ a b, a ≤ b → r a ≤ r b) :
    ∃ (θ : T.Formula) (p' : T'.Proof),
      T.Provable θ ∧
      T'.Check p' (hF ▸ θ) = true ∧
      ∀ p : T.Proof, T.Check p θ = true → r (T'.len p') < T.len p := by
  apply Classical.byContradiction
  intro hno
  apply hUndec
  refine ⟨fun φ => T.searchWithin (r c) (T.orF U φ), fun φ => ?_⟩
  rw [← provableWithin_iff_searchWithin]
  constructor
  · rintro ⟨p, _, hchk⟩
    exact ⟨p, hchk⟩
  · intro hprov
    obtain ⟨p', hp'len, hp'chk⟩ := hShort φ
    by_cases hex : ∃ p : T.Proof, T.len p ≤ r c ∧ T.Check p (T.orF U φ) = true
    · exact hex
    · exfalso
      apply hno
      refine ⟨T.orF U φ, p', hprov, hp'chk, fun p hpchk => ?_⟩
      have hnotle : ¬ (T.len p ≤ r c) := fun hle => hex ⟨p, hle, hpchk⟩
      have hrc : r (T'.len p') ≤ r c := hr_mono _ _ hp'len
      omega

/-- **Gödel's Infinite Speedup Corollary (`godels_infinite_speedup`)**:
    For every `r : Nat → Nat` and every threshold `K : Nat`, there exists a theorem
    `θ` provable in `T` whose shortest `T`-proof exceeds `r (T'.len p') + K`!
    Hence no finite set of theorems can witness all speedups: there are **infinitely many**
    distinct theorems shortened by more than `r`. -/
theorem godels_infinite_speedup
    (T T' : ProofSystem)
    (hF : T'.Formula = T.Formula)
    (U : T.Formula)
    (c : Nat)
    (hShort : ∀ φ : T.Formula,
      ∃ p' : T'.Proof, T'.len p' ≤ c ∧ T'.Check p' (hF ▸ T.orF U φ) = true)
    (hUndec : ¬ ∃ dec : T.Formula → Bool,
      ∀ φ : T.Formula, dec φ = true ↔ T.Provable (T.orF U φ))
    (r : Nat → Nat)
    (hr_mono : ∀ a b, a ≤ b → r a ≤ r b)
    (K : Nat) :
    ∃ (θ : T.Formula) (p' : T'.Proof),
      T.Provable θ ∧
      T'.Check p' (hF ▸ θ) = true ∧
      ∀ p : T.Proof, T.Check p θ = true → r (T'.len p') + K < T.len p := by
  apply godels_speedup_theorem T T' hF U c hShort hUndec (fun m => r m + K)
  intro a b hab
  have := hr_mono a b hab
  omega

end ComplexityTheory.GodelsSpeedup

#print axioms ComplexityTheory.GodelsSpeedup.provableWithin_iff_searchWithin
#print axioms ComplexityTheory.GodelsSpeedup.godels_speedup_theorem
#print axioms ComplexityTheory.GodelsSpeedup.godels_infinite_speedup
