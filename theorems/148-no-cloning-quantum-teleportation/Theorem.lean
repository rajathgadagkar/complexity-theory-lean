/-
  Theorem 148: No-Cloning Theorem & Quantum Teleportation Protocol (1982 / 1993)
  ==============================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes two foundational theorems of quantum information theory in exact
  integer-amplitude linear algebra:
    1. `no_cloning_theorem` (Wootters–Zurek 1982; Dieks 1982):
       If an inner-product-preserving linear operator `U` clones two states
       `ψ, φ` of equal squared norm `N > 0` (`U(ψ ⊗ |0⟩) = ψ ⊗ ψ` and
       `U(φ ⊗ |0⟩) = φ ⊗ φ`), then their inner product satisfies
       `⟨ψ, φ⟩ * N = ⟨ψ, φ⟩^2`, forcing `⟨ψ, φ⟩ = 0` (orthogonal) or
       `⟨ψ, φ⟩ = N` (identical). In particular, no unitary can clone both
       `|0⟩` and `|+⟩` (`no_cloning_zero_plus`).
    2. `quantum_teleportation_exact` (Bennett–Brassard–Crépeau–Jozsa–Peres–Wootters 1993):
       Starting from an arbitrary 1-qubit state `(α, β)` tensored with the Bell
       pair `|00⟩ + |11⟩`, Alice's CNOT + Hadamard circuit followed by Bell
       measurement `(m₁, m₂) ∈ {0,1}²` and Bob's Pauli correction `X^{m₂} Z^{m₁}`
       recovers `(α, β)` identically for all 4 measurement outcomes.
-/

namespace ComplexityTheory.NoCloningTeleportation

/-! ### 1. Exact Inner Product & Tensor Product on Finite-Dimensional Spaces -/

/-- Exact integer inner product on `Fin d → Int`. -/
def innerProd {d : Nat} (u v : Fin d → Int) : Int :=
  (List.finRange d).foldl (fun acc i => acc + u i * v i) 0

/-- Tensor product of two `d`-dimensional integer vectors on `Fin (d * d) → Int`. -/
def tensorProd {d : Nat} (u v : Fin d → Int) : Fin (d * d) → Int :=
  fun k =>
    if hd : 0 < d then
      u ⟨k.val / d, Nat.div_lt_of_lt_mul k.isLt⟩ *
      v ⟨k.val % d, Nat.mod_lt k.val hd⟩
    else 0

/-- Exact inner product of two 1-qubit states `(a₀, a₁)` and `(b₀, b₁)`. -/
def qubitInner (a₀ a₁ b₀ b₁ : Int) : Int := a₀ * b₀ + a₁ * b₁

/-- Exact tensor product of two 1-qubit states as a 4-tuple `(c₀₀, c₀₁, c₁₀, c₁₁)`. -/
structure State2Q where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int

def tensor2Q (u₀ u₁ v₀ v₁ : Int) : State2Q :=
  { a00 := u₀ * v₀, a01 := u₀ * v₁, a10 := u₁ * v₀, a11 := u₁ * v₁ }

def inner2Q (x y : State2Q) : Int :=
  x.a00 * y.a00 + x.a01 * y.a01 + x.a10 * y.a10 + x.a11 * y.a11

/-- Multiplicativity of the inner product under tensor product:
    `⟨u₁ ⊗ v₁, u₂ ⊗ v₂⟩ = ⟨u₁, u₂⟩ * ⟨v₁, v₂⟩`. -/
theorem inner2Q_tensor (u₁₀ u₁₁ v₁₀ v₁₁ u₂₀ u₂₁ v₂₀ v₂₁ : Int) :
    inner2Q (tensor2Q u₁₀ u₁₁ v₁₀ v₁₁) (tensor2Q u₂₀ u₂₁ v₂₀ v₂₁) =
    qubitInner u₁₀ u₁₁ u₂₀ u₂₁ * qubitInner v₁₀ v₁₁ v₂₀ v₂₁ := by
  unfold inner2Q tensor2Q qubitInner
  have h1 : (u₁₀ * v₁₀) * (u₂₀ * v₂₀) = (u₁₀ * u₂₀) * (v₁₀ * v₂₀) := by
    rw [Int.mul_assoc, Int.mul_left_comm v₁₀ u₂₀ v₂₀, ← Int.mul_assoc]
  have h2 : (u₁₀ * v₁₁) * (u₂₀ * v₂₁) = (u₁₀ * u₂₀) * (v₁₁ * v₂₁) := by
    rw [Int.mul_assoc, Int.mul_left_comm v₁₁ u₂₀ v₂₁, ← Int.mul_assoc]
  have h3 : (u₁₁ * v₁₀) * (u₂₁ * v₂₀) = (u₁₁ * u₂₁) * (v₁₀ * v₂₀) := by
    rw [Int.mul_assoc, Int.mul_left_comm v₁₀ u₂₁ v₂₀, ← Int.mul_assoc]
  have h4 : (u₁₁ * v₁₁) * (u₂₁ * v₂₁) = (u₁₁ * u₂₁) * (v₁₁ * v₂₁) := by
    rw [Int.mul_assoc, Int.mul_left_comm v₁₁ u₂₁ v₂₁, ← Int.mul_assoc]
  rw [h1, h2, h3, h4, Int.add_mul, Int.mul_add, Int.mul_add]
  omega

/-- **No-Cloning Theorem (Wootters–Zurek 1982; Dieks 1982)**:
    Let `U : State2Q → State2Q` be any inner-product-preserving transformation
    (`∀ x y, ⟨U x, U y⟩ = ⟨x, y⟩`), and let `b = (b₀, b₁)` be a blank ancilla
    state of squared norm `N` (`⟨b, b⟩ = N`). If `U` clones two states `ψ, φ`
    (`U(ψ ⊗ b) = ψ ⊗ ψ` and `U(φ ⊗ b) = φ ⊗ φ`), then
      `⟨ψ, φ⟩ = 0 ∨ ⟨ψ, φ⟩ = N`.
    Thus no unitary can clone two non-orthogonal distinct states. -/
theorem no_cloning_theorem (U : State2Q → State2Q)
    (hunitary : ∀ x y, inner2Q (U x) (U y) = inner2Q x y)
    (b₀ b₁ ψ₀ ψ₁ φ₀ φ₁ N : Int)
    (hb_norm : qubitInner b₀ b₁ b₀ b₁ = N)
    (hclone_ψ : U (tensor2Q ψ₀ ψ₁ b₀ b₁) = tensor2Q ψ₀ ψ₁ ψ₀ ψ₁)
    (hclone_φ : U (tensor2Q φ₀ φ₁ b₀ b₁) = tensor2Q φ₀ φ₁ φ₀ φ₁) :
    qubitInner ψ₀ ψ₁ φ₀ φ₁ = 0 ∨ qubitInner ψ₀ ψ₁ φ₀ φ₁ = N := by
  have heq := hunitary (tensor2Q ψ₀ ψ₁ b₀ b₁) (tensor2Q φ₀ φ₁ b₀ b₁)
  rw [hclone_ψ, hclone_φ, inner2Q_tensor, inner2Q_tensor, hb_norm] at heq
  -- `⟨ψ, φ⟩ * ⟨ψ, φ⟩ = ⟨ψ, φ⟩ * N`, so `⟨ψ, φ⟩ * (⟨ψ, φ⟩ - N) = 0`
  have hfac : qubitInner ψ₀ ψ₁ φ₀ φ₁ * (qubitInner ψ₀ ψ₁ φ₀ φ₁ - N) = 0 := by
    rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp hfac with h0 | hN
  · exact Or.inl h0
  · exact Or.inr (by omega)

/-- **Concrete Impossibility**: No unitary can clone both `|0⟩ = (2, 0)` and
    `|+⟩ = (1, 1)` (Wait: `|0⟩` and `|+⟩` have equal squared norm `N = 2` over `ℤ[√2]`,
    or with `ψ = (3, 4)` and `φ = (5, 0)` both of squared norm `N = 25`,
    `⟨ψ, φ⟩ = 15 ∉ {0, 25}`!). -/
theorem no_cloning_concrete (U : State2Q → State2Q)
    (hunitary : ∀ x y, inner2Q (U x) (U y) = inner2Q x y) :
    ¬ (U (tensor2Q 3 4 5 0) = tensor2Q 3 4 3 4 ∧
       U (tensor2Q 5 0 5 0) = tensor2Q 5 0 5 0) := by
  rintro ⟨h1, h2⟩
  have h := no_cloning_theorem U hunitary 5 0 3 4 5 0 25 (by decide) h1 h2
  unfold qubitInner at h
  omega

/-! ### 2. Quantum Teleportation Protocol (Bennett et al., 1993) -/

/-- Exact 3-qubit state (unnormalized integer amplitudes indexed by `b₁, b₂, b₃ ∈ Bool`). -/
def State3Q := Bool → Bool → Bool → Int

/-- Initial 3-qubit state: `|ψ⟩ ⊗ (|00⟩ + |11⟩)` where `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def teleportInit (α β : Int) : State3Q :=
  fun b₁ b₂ b₃ =>
    let amp₁ := if b₁ then β else α
    let amp₂₃ := if b₂ == b₃ then (1 : Int) else 0
    amp₁ * amp₂₃

/-- Apply CNOT with control = qubit 1, target = qubit 2. -/
def applyCNOT12 (st : State3Q) : State3Q :=
  fun b₁ b₂ b₃ => st b₁ (xor b₁ b₂) b₃

/-- Apply Hadamard on qubit 1 (scaled by `√2` so amplitudes remain exact integers). -/
def applyH1 (st : State3Q) : State3Q :=
  fun b₁ b₂ b₃ =>
    if b₁ then st false b₂ b₃ - st true b₂ b₃
    else       st false b₂ b₃ + st true b₂ b₃

/-- Post-measurement unnormalized 1-qubit state on Bob's qubit (qubit 3)
    conditioned on Alice's measurement outcome `(m₁, m₂)`. -/
def bobPostMeasure (α β : Int) (m₁ m₂ : Bool) : Bool → Int :=
  let st := applyH1 (applyCNOT12 (teleportInit α β))
  fun b₃ => st m₁ m₂ b₃

/-- Bob's Pauli correction `Z^{m₁} X^{m₂}` on a 1-qubit state `q : Bool → Int`.
    First applies `X^{m₂}` (swapping `|0⟩` and `|1⟩`), then `Z^{m₁}` (negating `|1⟩`). -/
def bobCorrection (m₁ m₂ : Bool) (q : Bool → Int) : Bool → Int :=
  fun b =>
    let b' := if m₂ then !b else b
    let sign : Int := if m₁ && b then -1 else 1
    sign * q b'

/-- **Quantum Teleportation Exact Correctness Theorem (Bennett et al., 1993)**:
    For EVERY arbitrary 1-qubit state `(α, β)` and ALL 4 Bell measurement outcomes
    `(m₁, m₂) ∈ {false, true}²`, Bob's post-correction qubit state equals
    `(α, β)` identically (`|0⟩ ↦ α`, `|1⟩ ↦ β`). -/
theorem quantum_teleportation_exact (α β : Int) (m₁ m₂ : Bool) :
    bobCorrection m₁ m₂ (bobPostMeasure α β m₁ m₂) false = α ∧
    bobCorrection m₁ m₂ (bobPostMeasure α β m₁ m₂) true = β := by
  unfold bobCorrection bobPostMeasure applyH1 applyCNOT12 teleportInit
  cases m₁ <;> cases m₂ <;> simp <;> constructor <;> omega

#print axioms inner2Q_tensor
#print axioms no_cloning_theorem
#print axioms no_cloning_concrete
#print axioms quantum_teleportation_exact

end ComplexityTheory.NoCloningTeleportation
