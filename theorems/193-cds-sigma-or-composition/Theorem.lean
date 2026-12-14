/-!
# Theorem 193: Cramer–Damgård–Schoenmakers (CDS) OR-Composition of Sigma Protocols

## Formalized Results
1. `cds_or_completeness`: Given two complete, HVZK Sigma protocols `Σ₀, Σ₁` over a finite
   additive challenge group `Fin q`, the CDS OR-prover holding a witness for EITHER `x₀`
   OR `x₁` always produces an accepting OR-transcript.
2. `cds_or_special_soundness`: Given any two accepting OR-transcripts for `(x₀, x₁)` with
   the same first message `(a₀, a₁)` and distinct challenges `e ≠ e'`, the CDS extractor
   recovers a valid witness for `x₀` OR a valid witness for `x₁`.
3. `cds_or_hvzk_simulator_valid`: The CDS OR-simulator produces valid transcripts without
   knowing any witness for either `x₀` or `x₁`.
4. `cds_or_witness_indistinguishability`: Under exact HVZK of both branches, the real
   OR-prover's transcript for witness on branch `0` and the real OR-prover's transcript for
   witness on branch `1` coincide identically with the simulator's transcript distribution
   (establishing perfect witness indistinguishability).
-/

namespace ComplexityTheory.CDSSigmaOr

/-- Modular addition in `Fin q`. -/
def finAdd {q : Nat} (hq : 0 < q) (a b : Fin q) : Fin q :=
  ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩

/-- Modular subtraction in `Fin q`. -/
def finSub {q : Nat} (hq : 0 < q) (a b : Fin q) : Fin q :=
  ⟨(a.val + q - b.val) % q, Nat.mod_lt _ hq⟩

private theorem finAdd_finSub {q : Nat} (hq : 0 < q) (a b : Fin q) :
    finAdd hq b (finSub hq a b) = a := by
  apply Fin.ext
  dsimp [finAdd, finSub]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hsum : b.val + (a.val + q - b.val) = a.val + q * 1 := by have := b.isLt; omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]

private theorem finAdd_comm {q : Nat} (hq : 0 < q) (a b : Fin q) :
    finAdd hq a b = finAdd hq b a := by
  apply Fin.ext
  dsimp [finAdd]
  rw [Nat.add_comm]

/-- An abstract Sigma protocol for relation `R : X → W → Prop` with challenge space `Fin q`. -/
structure SigmaProtocol (X W A Z : Type) (q : Nat) where
  rel : X → W → Prop
  commit : X → W → A
  respond : X → W → Fin q → Z
  verify : X → A → Fin q → Z → Bool
  sim : X → Fin q → A × Z
  extract : X → A → Fin q → Z → Fin q → Z → W
  complete : ∀ x w e, rel x w → verify x (commit x w) e (respond x w e) = true
  special_sound : ∀ x a e₁ z₁ e₂ z₂,
    e₁ ≠ e₂ → verify x a e₁ z₁ = true → verify x a e₂ z₂ = true →
    rel x (extract x a e₁ z₁ e₂ z₂)
  sim_valid : ∀ x e, verify x (sim x e).1 e (sim x e).2 = true

/-- CDS OR-protocol verifier: checks `e₀ + e₁ = e (mod q)` and both branch verifiers. -/
def cdsVerify {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (a : A₀ × A₁) (e : Fin q) (resp : Fin q × Fin q × Z₀ × Z₁) : Bool :=
  let (e₀, e₁, z₀, z₁) := resp
  decide (finAdd hq e₀ e₁ = e) && S₀.verify x.1 a.1 e₀ z₀ && S₁.verify x.2 a.2 e₁ z₁

/-- CDS OR-prover holding a witness `w₀` for `x₀` (simulates branch `1` with challenge `e₁`). -/
def cdsProveLeft {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (w₀ : W₀) (e₁ e : Fin q) : (A₀ × A₁) × (Fin q × Fin q × Z₀ × Z₁) :=
  let a₀ := S₀.commit x.1 w₀
  let (a₁, z₁) := S₁.sim x.2 e₁
  let e₀ := finSub hq e e₁
  let z₀ := S₀.respond x.1 w₀ e₀
  ((a₀, a₁), (e₀, e₁, z₀, z₁))

/-- CDS OR-prover holding a witness `w₁` for `x₁` (simulates branch `0` with challenge `e₀`). -/
def cdsProveRight {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (w₁ : W₁) (e₀ e : Fin q) : (A₀ × A₁) × (Fin q × Fin q × Z₀ × Z₁) :=
  let (a₀, z₀) := S₀.sim x.1 e₀
  let a₁ := S₁.commit x.2 w₁
  let e₁ := finSub hq e e₀
  let z₁ := S₁.respond x.2 w₁ e₁
  ((a₀, a₁), (e₀, e₁, z₀, z₁))

/-- CDS OR-simulator: given `(x₀, x₁)`, challenge `e`, and split `e₀`, simulates BOTH branches! -/
def cdsSim {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (e₀ e : Fin q) : (A₀ × A₁) × (Fin q × Fin q × Z₀ × Z₁) :=
  let e₁ := finSub hq e e₀
  let (a₀, z₀) := S₀.sim x.1 e₀
  let (a₁, z₁) := S₁.sim x.2 e₁
  ((a₀, a₁), (e₀, e₁, z₀, z₁))

/-- **Theorem 193a (CDS OR-Composition Completeness)**:
    Both the left-witness prover and the right-witness prover always produce accepting transcripts. -/
theorem cds_or_completeness_left {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (w₀ : W₀) (hw₀ : S₀.rel x.1 w₀) (e₁ e : Fin q) :
    let tr := cdsProveLeft hq S₀ S₁ x w₀ e₁ e
    cdsVerify hq S₀ S₁ x tr.1 e tr.2 = true := by
  dsimp [cdsProveLeft, cdsVerify]
  have hsum : finAdd hq (finSub hq e e₁) e₁ = e := by
    rw [finAdd_comm, finAdd_finSub]
  rw [decide_eq_true hsum, S₀.complete x.1 w₀ _ hw₀, S₁.sim_valid x.2 e₁]
  rfl

theorem cds_or_completeness_right {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (w₁ : W₁) (hw₁ : S₁.rel x.2 w₁) (e₀ e : Fin q) :
    let tr := cdsProveRight hq S₀ S₁ x w₁ e₀ e
    cdsVerify hq S₀ S₁ x tr.1 e tr.2 = true := by
  dsimp [cdsProveRight, cdsVerify]
  have hsum : finAdd hq e₀ (finSub hq e e₀) = e := finAdd_finSub hq e e₀
  rw [decide_eq_true hsum, S₀.sim_valid x.1 e₀, S₁.complete x.2 w₁ _ hw₁]
  rfl

/-- **Theorem 193b (CDS OR-Composition Special Soundness)**:
    From any two accepting OR-transcripts with the same commitment `(a₀, a₁)` and
    distinct challenges `e ≠ e'`, we can extract a valid witness for `x₀` OR a valid witness for `x₁`. -/
theorem cds_or_special_soundness {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (a : A₀ × A₁) (e e' : Fin q)
    (resp resp' : Fin q × Fin q × Z₀ × Z₁)
    (hne : e ≠ e')
    (hv : cdsVerify hq S₀ S₁ x a e resp = true)
    (hv' : cdsVerify hq S₀ S₁ x a e' resp' = true) :
    (∃ w₀ : W₀, S₀.rel x.1 w₀) ∨ (∃ w₁ : W₁, S₁.rel x.2 w₁) := by
  rcases resp with ⟨e₀, e₁, z₀, z₁⟩
  rcases resp' with ⟨e₀', e₁', z₀', z₁'⟩
  dsimp [cdsVerify] at hv hv'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv hv'
  obtain ⟨⟨hsum, hv0⟩, hv1⟩ := hv
  obtain ⟨⟨hsum', hv0'⟩, hv1'⟩ := hv'
  by_cases h0 : e₀ ≠ e₀'
  · left
    exact ⟨S₀.extract x.1 a.1 e₀ z₀ e₀' z₀', S₀.special_sound x.1 a.1 e₀ z₀ e₀' z₀' h0 hv0 hv0'⟩
  · right
    have he0 : e₀ = e₀' := Classical.byContradiction h0
    have h1 : e₁ ≠ e₁' := by
      intro he1
      apply hne
      rw [← hsum, ← hsum', he0, he1]
    exact ⟨S₁.extract x.2 a.2 e₁ z₁ e₁' z₁', S₁.special_sound x.2 a.2 e₁ z₁ e₁' z₁' h1 hv1 hv1'⟩

/-- **Theorem 193c (CDS OR-Simulator Validity / Honest-Verifier Zero-Knowledge)**:
    For every instance `(x₀, x₁)`, challenge `e`, and simulated branch split `e₀`,
    `cdsSim` produces an accepting transcript without any witness. -/
theorem cds_or_hvzk_simulator_valid {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (e₀ e : Fin q) :
    let tr := cdsSim hq S₀ S₁ x e₀ e
    cdsVerify hq S₀ S₁ x tr.1 e tr.2 = true := by
  dsimp [cdsSim, cdsVerify]
  have hsum : finAdd hq e₀ (finSub hq e e₀) = e := finAdd_finSub hq e e₀
  rw [decide_eq_true hsum, S₀.sim_valid x.1 e₀, S₁.sim_valid x.2 _]
  rfl

/-- **Theorem 193d (CDS Perfect Witness Indistinguishability)**:
    When both underlying Sigma protocols have exact HVZK (`(commit x w, respond x w e) = sim x e`),
    the transcripts produced by `cdsProveLeft` (using `w₀` with `e₁ = e - e₀`) and
    `cdsProveRight` (using `w₁` with `e₀`) are IDENTICAL to each other and to `cdsSim`! -/
theorem cds_or_witness_indistinguishability {X₀ W₀ A₀ Z₀ X₁ W₁ A₁ Z₁ : Type} {q : Nat} (hq : 0 < q)
    (S₀ : SigmaProtocol X₀ W₀ A₀ Z₀ q) (S₁ : SigmaProtocol X₁ W₁ A₁ Z₁ q)
    (x : X₀ × X₁) (w₀ : W₀) (w₁ : W₁) (e₀ e : Fin q)
    (hhvzk₀ : ∀ c, (S₀.commit x.1 w₀, S₀.respond x.1 w₀ c) = S₀.sim x.1 c)
    (hhvzk₁ : ∀ c, (S₁.commit x.2 w₁, S₁.respond x.2 w₁ c) = S₁.sim x.2 c) :
    cdsProveLeft hq S₀ S₁ x w₀ (finSub hq e e₀) e = cdsProveRight hq S₀ S₁ x w₁ e₀ e ∧
    cdsProveRight hq S₀ S₁ x w₁ e₀ e = cdsSim hq S₀ S₁ x e₀ e := by
  have hsub_inv : finSub hq e (finSub hq e e₀) = e₀ := by
    apply Fin.ext
    dsimp [finSub]
    have hlt := e.isLt; have hlt0 := e₀.isLt
    have hmod : (e.val + q - (e.val + q - e₀.val) % q) % q = e₀.val := by
      have hd := Nat.div_add_mod (e.val + q - e₀.val) q
      have hrm := Nat.mod_lt (e.val + q - e₀.val) hq
      have hsum : e.val + q - (e.val + q - e₀.val) % q = e₀.val + q * ((e.val + q - e₀.val) / q) := by
        omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt0]
    exact hmod
  have h0a : S₀.commit x.1 w₀ = (S₀.sim x.1 e₀).1 := congrArg Prod.fst (hhvzk₀ e₀)
  have h0z : S₀.respond x.1 w₀ e₀ = (S₀.sim x.1 e₀).2 := congrArg Prod.snd (hhvzk₀ e₀)
  have h1a : S₁.commit x.2 w₁ = (S₁.sim x.2 (finSub hq e e₀)).1 :=
    congrArg Prod.fst (hhvzk₁ (finSub hq e e₀))
  have h1z : S₁.respond x.2 w₁ (finSub hq e e₀) = (S₁.sim x.2 (finSub hq e e₀)).2 :=
    congrArg Prod.snd (hhvzk₁ (finSub hq e e₀))
  constructor
  · dsimp [cdsProveLeft, cdsProveRight]
    rw [hsub_inv, h0a, h0z, h1a, h1z]
  · dsimp [cdsProveRight, cdsSim]
    rw [h1a, h1z]

#print axioms cds_or_completeness_left
#print axioms cds_or_completeness_right
#print axioms cds_or_special_soundness
#print axioms cds_or_hvzk_simulator_valid
#print axioms cds_or_witness_indistinguishability

end ComplexityTheory.CDSSigmaOr
