/-!
# Theorem 173: Superdense Coding & Bell-Basis Orthonormality

In 1992, Charles Bennett and Stephen Wiesner proved **Superdense Coding**: by sharing
a single 2-qubit maximally entangled EPR pair `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`, Alice can
transmit **two classical bits `(b₁, b₂) ∈ {0, 1}²`** to Bob by applying a single-qubit
Pauli gate (`I, Z, X, ZX`) to her half of the EPR pair and sending just **one qubit**,
which Bob decodes deterministically in the Bell basis via `(H ⊗ I) · CNOT`.

We formalize the complete exact quantum algebra in pure Lean 4 (scaled by `√2` so all
amplitudes are exact integers in `Int` with zero floating-point approximation):
1. `bell_basis_orthonormal`: The four Bell states `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩` satisfy
   exact orthogonality and uniform norm `⟨B_a, B_b⟩ = if a = b then 2 else 0`.
2. `alice_pauli_produces_bell`: Applying Alice's single-qubit gate `aliceGate b₁ b₂ ⊗ I`
   to `|Φ⁺⟩` maps the 4 messages `(b₁, b₂)` bijectively onto the 4 Bell states.
3. `superdense_coding_exact`: For every 2-bit message `(b₁, b₂) : Bool × Bool`, Bob's
   Bell-basis decoding `(H ⊗ I) · CNOT · (aliceGate b₁ b₂ ⊗ I) |Φ⁺⟩` equals `2 · |b₁ b₂⟩`
   (exact 100% deterministic recovery of both classical bits).
-/

namespace ComplexityTheory.SuperdenseCoding

/-- Exact 2-qubit state vector `(α₀₀, α₀₁, α₁₀, α₁₁)` in the computational basis
    `{|00⟩, |01⟩, |10⟩, |11⟩}` (amplitudes in `Int` up to a global scalar). -/
abbrev QState2 := Fin 4 → Int

/-- Exact inner product `⟨u, v⟩ = ∑_{i=0}^3 u_i · v_i`. -/
def inner2 (u v : QState2) : Int :=
  u ⟨0, by omega⟩ * v ⟨0, by omega⟩ +
  u ⟨1, by omega⟩ * v ⟨1, by omega⟩ +
  u ⟨2, by omega⟩ * v ⟨2, by omega⟩ +
  u ⟨3, by omega⟩ * v ⟨3, by omega⟩

/-- Computational basis state `|b₁ b₂⟩` scaled by `c : Int`. -/
def compBasis (c : Int) (b₁ b₂ : Bool) : QState2 :=
  let idx : Nat := (if b₁ then 2 else 0) + (if b₂ then 1 else 0)
  fun i => if i.val = idx then c else 0

/-- The four Bell basis states (each scaled by `√2`, so squared norm `= 2`):
    - `(false, false) ↦ |Φ⁺⟩ = (1, 0, 0, 1)`
    - `(false, true)  ↦ |Ψ⁺⟩ = (0, 1, 1, 0)`
    - `(true,  false) ↦ |Φ⁻⟩ = (1, 0, 0, -1)`
    - `(true,  true)  ↦ |Ψ⁻⟩ = (0, 1, -1, 0)` -/
def bellState (b₁ b₂ : Bool) : QState2 :=
  match b₁, b₂ with
  | false, false => fun i => match i.val with | 0 => 1 | 3 => 1 | _ => 0
  | false, true  => fun i => match i.val with | 1 => 1 | 2 => 1 | _ => 0
  | true,  false => fun i => match i.val with | 0 => 1 | 3 => -1 | _ => 0
  | true,  true  => fun i => match i.val with | 1 => 1 | 2 => -1 | _ => 0

/-- Shared EPR pair `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
def eprPair : QState2 := bellState false false

/-- **Theorem 1 (Bell-Basis Orthonormality)**:
    The four Bell states form an exact orthogonal basis of `ℂ⁴` with uniform squared norm `2`. -/
theorem bell_basis_orthonormal (a₁ a₂ b₁ b₂ : Bool) :
    inner2 (bellState a₁ a₂) (bellState b₁ b₂) =
    if a₁ = b₁ ∧ a₂ = b₂ then 2 else 0 := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-! ### Alice's Single-Qubit Gates on Qubit 0 (`U ⊗ I`) -/

/-- `I ⊗ I` on 2 qubits. -/
def gateI0 (ψ : QState2) : QState2 := ψ

/-- `Z ⊗ I` on 2 qubits: flips sign of `|10⟩` (index 2) and `|11⟩` (index 3). -/
def gateZ0 (ψ : QState2) : QState2 :=
  fun i => match i with
    | ⟨0, _⟩ => ψ ⟨0, by omega⟩
    | ⟨1, _⟩ => ψ ⟨1, by omega⟩
    | ⟨2, _⟩ => -ψ ⟨2, by omega⟩
    | ⟨3, _⟩ => -ψ ⟨3, by omega⟩

/-- `X ⊗ I` on 2 qubits: swaps `|00⟩ ↔ |10⟩` (0 ↔ 2) and `|01⟩ ↔ |11⟩` (1 ↔ 3). -/
def gateX0 (ψ : QState2) : QState2 :=
  fun i => match i with
    | ⟨0, _⟩ => ψ ⟨2, by omega⟩
    | ⟨1, _⟩ => ψ ⟨3, by omega⟩
    | ⟨2, _⟩ => ψ ⟨0, by omega⟩
    | ⟨3, _⟩ => ψ ⟨1, by omega⟩

/-- Alice's single-qubit encoding gate for 2-bit message `(b₁, b₂)`:
    apply `X` iff `b₂ = true`, then apply `Z` iff `b₁ = true`. -/
def aliceEncode (b₁ b₂ : Bool) (ψ : QState2) : QState2 :=
  let ψ₁ := if b₂ then gateX0 ψ else gateI0 ψ
  if b₁ then gateZ0 ψ₁ else gateI0 ψ₁

/-- **Theorem 2 (Alice's Single-Qubit Encoding Generates the Bell Basis)**:
    For every 2-bit message `(b₁, b₂)`, applying `aliceEncode b₁ b₂` to qubit 0 of
    the shared EPR pair `|Φ⁺⟩` produces the corresponding Bell state `bellState b₁ b₂`. -/
theorem alice_pauli_produces_bell (b₁ b₂ : Bool) :
    aliceEncode b₁ b₂ eprPair = bellState b₁ b₂ := by
  funext i
  cases b₁ <;> cases b₂ <;> match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-! ### Bob's Bell-Basis Decoding Circuit `(H ⊗ I) · CNOT` -/

/-- `CNOT` with control = qubit 0, target = qubit 1: swaps `|10⟩ ↔ |11⟩` (2 ↔ 3). -/
def gateCNOT (ψ : QState2) : QState2 :=
  fun i => match i with
    | ⟨0, _⟩ => ψ ⟨0, by omega⟩
    | ⟨1, _⟩ => ψ ⟨1, by omega⟩
    | ⟨2, _⟩ => ψ ⟨3, by omega⟩
    | ⟨3, _⟩ => ψ ⟨2, by omega⟩

/-- Scaled Hadamard `(√2 · H) ⊗ I` on qubit 0:
    `|0, q⟩ ↦ |0, q⟩ + |1, q⟩`, `|1, q⟩ ↦ |0, q⟩ - |1, q⟩`. -/
def gateH0 (ψ : QState2) : QState2 :=
  fun i => match i with
    | ⟨0, _⟩ => ψ ⟨0, by omega⟩ + ψ ⟨2, by omega⟩
    | ⟨1, _⟩ => ψ ⟨1, by omega⟩ + ψ ⟨3, by omega⟩
    | ⟨2, _⟩ => ψ ⟨0, by omega⟩ - ψ ⟨2, by omega⟩
    | ⟨3, _⟩ => ψ ⟨1, by omega⟩ - ψ ⟨3, by omega⟩

/-- Bob's Bell-basis decoder `(√2 · H ⊗ I) · CNOT`. -/
def bobDecode (ψ : QState2) : QState2 :=
  gateH0 (gateCNOT ψ)

/-- **Theorem 3 (Superdense Coding Exactness — Bennett & Wiesner 1992)**:
    For every 2-bit message `(b₁, b₂) : Bool × Bool`, Bob's Bell-basis decoding of
    Alice's single-qubit-encoded EPR pair recovers `2 · |b₁ b₂⟩` deterministically
    (amplitude `2` on `|b₁ b₂⟩` and `0` on all other 3 basis states, i.e., unit
    probability `|2 / (√2 · √2)|² = 1`). -/
theorem superdense_coding_exact (b₁ b₂ : Bool) :
    bobDecode (aliceEncode b₁ b₂ eprPair) = compBasis 2 b₁ b₂ := by
  funext i
  cases b₁ <;> cases b₂ <;> match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- **Unitarity Preservation**: Both `aliceEncode` and `gateCNOT` preserve inner products
    identically, and `gateH0` scales inner products by `2` (since `(√2 H)† (√2 H) = 2 I`). -/
theorem bobDecode_scales_inner (u v : QState2) :
    inner2 (bobDecode u) (bobDecode v) = 2 * inner2 u v := by
  simp only [bobDecode, gateH0, gateCNOT, inner2]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

#print axioms bell_basis_orthonormal
#print axioms alice_pauli_produces_bell
#print axioms superdense_coding_exact
#print axioms bobDecode_scales_inner

end ComplexityTheory.SuperdenseCoding
