/-!
# Theorem 199: Quantum Error Correction — 3-Qubit Bit/Phase-Flip & 9-Qubit Shor Code

## Formalized Results
1. `bitflip_code_corrects_any_single_X`: The 3-qubit bit-flip code (`|000⟩, |111⟩`) with
   syndrome-controlled recovery exactly restores any logical state `α|0_L⟩ + β|1_L⟩` after
   no error or any single-qubit `X_i` error (`i ∈ Fin 3`).
2. `phaseflip_code_corrects_any_single_Z`: The 3-qubit phase-flip code (`|+++⟩, |---⟩`) with
   Hadamard-conjugated syndrome recovery exactly restores `8 • (α|0_L⟩ + β|1_L⟩)` after no
   error or any single-qubit `Z_i` error (`i ∈ Fin 3`).
3. `shor_code_corrects_any_single_pauli`: Shor's 9-qubit concatenated code
   (`(|000⟩ ± |111⟩)^{⊗ 3}`) with two-stage (intra-block bit-flip + inter-block phase-flip)
   syndrome recovery exactly restores `8 • encodeShor α β` (up to the exact global phase `i`
   for `Y = i X Z`) after ANY single-qubit Pauli error `E ∈ {I, X, Y, Z}` on ANY of the 9
   qubits `(b, j) : Fin 3 × Fin 3`!
-/

namespace ComplexityTheory.QuantumErrorCorrectionShor

/-! ### Part 1: Exact Gaussian Integer Amplitudes `ℤ[i]` -/

/-- Complex integer `re + im·i ∈ ℤ[i]`. -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def GaussInt.neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def GaussInt.smul (k : Int) (x : GaussInt) : GaussInt := ⟨k * x.re, k * x.im⟩
def GaussInt.mulI (x : GaussInt) : GaussInt := ⟨-x.im, x.re⟩

instance : Add GaussInt := ⟨GaussInt.add⟩
instance : Neg GaussInt := ⟨GaussInt.neg⟩

private theorem gi_add_def (x y : GaussInt) : x + y = ⟨x.re + y.re, x.im + y.im⟩ := rfl
private theorem gi_neg_def (x : GaussInt) : -x = ⟨-x.re, -x.im⟩ := rfl

private theorem gi_add_zero (x : GaussInt) : x + GaussInt.zero = x := by
  cases x; simp only [gi_add_def, GaussInt.zero, GaussInt.mk.injEq]; constructor <;> omega

private theorem gi_zero_add (x : GaussInt) : GaussInt.zero + x = x := by
  cases x; simp only [gi_add_def, GaussInt.zero, GaussInt.mk.injEq]; constructor <;> omega

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ i : Fin 3, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- Single-qubit Pauli error types. -/
inductive PauliErr where
  | I | X | Z | Y

/-! ### Part 2: 3-Qubit Bit-Flip Code -/

/-- A 3-qubit state vector over `ℤ[i]`. -/
abbrev State3 := Bool → Bool → Bool → GaussInt

/-- Encode `α|0⟩ + β|1⟩` into the 3-qubit bit-flip code `α|000⟩ + β|111⟩`. -/
def encodeBitFlip (α β : GaussInt) : State3 :=
  fun b₀ b₁ b₂ =>
    if b₀ = false ∧ b₁ = false ∧ b₂ = false then α
    else if b₀ = true ∧ b₁ = true ∧ b₂ = true then β
    else GaussInt.zero

/-- Apply `X` on qubit `i ∈ Fin 3`. -/
def applyX3 (i : Fin 3) (ψ : State3) : State3 :=
  fun b₀ b₁ b₂ =>
    match i.val with
    | 0 => ψ (!b₀) b₁ b₂
    | 1 => ψ b₀ (!b₁) b₂
    | _ => ψ b₀ b₁ (!b₂)

/-- Apply `Z` on qubit `i ∈ Fin 3`. -/
def applyZ3 (i : Fin 3) (ψ : State3) : State3 :=
  fun b₀ b₁ b₂ =>
    match i.val with
    | 0 => if b₀ then -ψ b₀ b₁ b₂ else ψ b₀ b₁ b₂
    | 1 => if b₁ then -ψ b₀ b₁ b₂ else ψ b₀ b₁ b₂
    | _ => if b₂ then -ψ b₀ b₁ b₂ else ψ b₀ b₁ b₂

/-- Bit-flip syndrome recovery mapping the single-error subspace back to `{|000⟩, |111⟩}`. -/
def recoverBitFlip (ψ : State3) : State3 :=
  fun b₀ b₁ b₂ =>
    if b₀ = false ∧ b₁ = false ∧ b₂ = false then
      ψ false false false + ψ true false false + ψ false true false + ψ false false true
    else if b₀ = true ∧ b₁ = true ∧ b₂ = true then
      ψ true true true + ψ false true true + ψ true false true + ψ true true false
    else GaussInt.zero

/-- **Theorem 199a (3-Qubit Bit-Flip Code Exact Recovery)**:
    For any logical state `(α, β)`, `recoverBitFlip` exactly recovers `encodeBitFlip α β`
    under no error and under any single-qubit `X_i` error (`i ∈ Fin 3`). -/
theorem bitflip_code_corrects_any_single_X (α β : GaussInt) :
    recoverBitFlip (encodeBitFlip α β) = encodeBitFlip α β ∧
    ∀ i : Fin 3, recoverBitFlip (applyX3 i (encodeBitFlip α β)) = encodeBitFlip α β := by
  constructor
  · funext b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;>
      simp [recoverBitFlip, encodeBitFlip, gi_add_zero]
  · apply fin3_cases <;> (
      funext b₀ b₁ b₂
      cases b₀ <;> cases b₁ <;> cases b₂ <;>
        simp [recoverBitFlip, applyX3, encodeBitFlip, gi_add_zero, gi_zero_add])

/-! ### Part 3: 3-Qubit Phase-Flip Code -/

/-- Sign `(-1)^b` applied to a Gaussian integer. -/
def signBool (b : Bool) (x : GaussInt) : GaussInt :=
  if b then -x else x

/-- Exact unnormalized 3-qubit Hadamard transform `H^{⊗ 3}` (`(H^{⊗ 3})² = 8 · I`). -/
def hadamard3 (ψ : State3) : State3 :=
  fun b₀ b₁ b₂ =>
    let term (y₀ y₁ y₂ : Bool) : GaussInt :=
      signBool (xor (b₀ && y₀) (xor (b₁ && y₁) (b₂ && y₂))) (ψ y₀ y₁ y₂)
    term false false false + term false false true +
    term false true false + term false true true +
    term true false false + term true false true +
    term true true false + term true true true

/-- Encode `α|0⟩ + β|1⟩` into the 3-qubit phase-flip code `α|+++⟩ + β|---⟩` (scaled by `2√2`). -/
def encodePhaseFlip (α β : GaussInt) : State3 :=
  hadamard3 (encodeBitFlip α β)

/-- Phase-flip recovery: conjugate `recoverBitFlip` by `hadamard3`. -/
def recoverPhaseFlip (ψ : State3) : State3 :=
  hadamard3 (recoverBitFlip (hadamard3 ψ))

private theorem hadamard3_involution (ψ : State3) :
    hadamard3 (hadamard3 ψ) = fun b₀ b₁ b₂ => GaussInt.smul 8 (ψ b₀ b₁ b₂) := by
  funext b₀ b₁ b₂
  cases b₀ <;> cases b₁ <;> cases b₂ <;> (
    simp only [hadamard3, signBool, gi_add_def, gi_neg_def, GaussInt.smul, GaussInt.mk.injEq,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    constructor <;> omega)

private theorem hadamard3_applyZ3 (i : Fin 3) (ψ : State3) :
    hadamard3 (applyZ3 i ψ) = applyX3 i (hadamard3 ψ) := by
  revert i
  apply fin3_cases <;> (
    funext b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;> (
      simp only [hadamard3, applyZ3, applyX3, signBool, gi_add_def, gi_neg_def, GaussInt.mk.injEq,
        Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      try (constructor <;> omega)))

private theorem recoverBitFlip_smul (k : Int) (ψ : State3) :
    recoverBitFlip (fun b₀ b₁ b₂ => GaussInt.smul k (ψ b₀ b₁ b₂)) =
    fun b₀ b₁ b₂ => GaussInt.smul k (recoverBitFlip ψ b₀ b₁ b₂) := by
  funext b₀ b₁ b₂
  cases b₀ <;> cases b₁ <;> cases b₂ <;> (
    simp only [recoverBitFlip, gi_add_def, GaussInt.smul, GaussInt.zero, GaussInt.mk.injEq,
      and_self, and_false, false_and, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false,
      Int.mul_zero]
    try (constructor <;> (repeat rw [Int.mul_add]) <;> omega)
    try (constructor <;> omega))

private theorem hadamard3_smul (k : Int) (ψ : State3) :
    hadamard3 (fun b₀ b₁ b₂ => GaussInt.smul k (ψ b₀ b₁ b₂)) =
    fun b₀ b₁ b₂ => GaussInt.smul k (hadamard3 ψ b₀ b₁ b₂) := by
  funext b₀ b₁ b₂
  cases b₀ <;> cases b₁ <;> cases b₂ <;> (
    simp only [hadamard3, signBool, gi_add_def, gi_neg_def, GaussInt.smul, GaussInt.mk.injEq,
      Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    constructor <;> (repeat rw [Int.mul_add]; repeat rw [Int.mul_neg]) <;> omega)

/-- **Theorem 199b (3-Qubit Phase-Flip Code Exact Recovery)**:
    For any logical state `(α, β)`, `recoverPhaseFlip` exactly recovers `8 • encodePhaseFlip α β`
    under no error and under any single-qubit `Z_i` error (`i ∈ Fin 3`). -/
theorem phaseflip_code_corrects_any_single_Z (α β : GaussInt) :
    recoverPhaseFlip (encodePhaseFlip α β) = (fun b₀ b₁ b₂ => GaussInt.smul 8 (encodePhaseFlip α β b₀ b₁ b₂)) ∧
    ∀ i : Fin 3, recoverPhaseFlip (applyZ3 i (encodePhaseFlip α β)) =
      (fun b₀ b₁ b₂ => GaussInt.smul 8 (encodePhaseFlip α β b₀ b₁ b₂)) := by
  obtain ⟨hI, hX⟩ := bitflip_code_corrects_any_single_X α β
  constructor
  · unfold recoverPhaseFlip encodePhaseFlip
    rw [hadamard3_involution, recoverBitFlip_smul, hI, hadamard3_smul]
  · intro i
    unfold recoverPhaseFlip encodePhaseFlip
    rw [hadamard3_applyZ3, hadamard3_involution]
    have hcomm : applyX3 i (fun b₀ b₁ b₂ => GaussInt.smul 8 (encodeBitFlip α β b₀ b₁ b₂)) =
        fun b₀ b₁ b₂ => GaussInt.smul 8 (applyX3 i (encodeBitFlip α β) b₀ b₁ b₂) := by
      revert i
      apply fin3_cases <;> rfl
    rw [hcomm, recoverBitFlip_smul, hX i, hadamard3_smul]

/-! ### Part 4: Shor's 9-Qubit Quantum Error-Correcting Code (1995) -/

/-- A 9-qubit state vector arranged as 3 blocks of 3 qubits. -/
abbrev Block3 := Bool × Bool × Bool
abbrev State9 := Block3 → Block3 → Block3 → GaussInt

/-- Whether a 3-qubit block is in the repetition code subspace (`000` or `111`). -/
def isCodeBlock (B : Block3) : Bool :=
  (B == (false, false, false)) || (B == (true, true, true))

/-- Shor's 9-qubit encoding (unnormalized by `2√2`):
    `|0_L⟩ = (|000⟩ + |111⟩)^{⊗ 3}`, `|1_L⟩ = (|000⟩ - |111⟩)^{⊗ 3}`. -/
def encodeShor (α β : GaussInt) : State9 :=
  fun B₀ B₁ B₂ =>
    if isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂ then
      encodePhaseFlip α β B₀.1 B₁.1 B₂.1
    else GaussInt.zero

/-- Apply `X` on qubit `j ∈ Fin 3` of a 3-qubit block `B`. -/
def flipInBlock (j : Fin 3) (B : Block3) : Block3 :=
  match j.val with
  | 0 => (!B.1, B.2.1, B.2.2)
  | 1 => (B.1, !B.2.1, B.2.2)
  | _ => (B.1, B.2.1, !B.2.2)

/-- Read bit `j ∈ Fin 3` of a 3-qubit block `B`. -/
def bitInBlock (j : Fin 3) (B : Block3) : Bool :=
  match j.val with
  | 0 => B.1
  | 1 => B.2.1
  | _ => B.2.2

/-- Apply Pauli error `E ∈ {I, X, Z, Y}` on qubit `(b, j) : Fin 3 × Fin 3` of a 9-qubit state. -/
def applyPauli9 (E : PauliErr) (b j : Fin 3) (ψ : State9) : State9 :=
  let applyX (φ : State9) : State9 := fun B₀ B₁ B₂ =>
    match b.val with
    | 0 => φ (flipInBlock j B₀) B₁ B₂
    | 1 => φ B₀ (flipInBlock j B₁) B₂
    | _ => φ B₀ B₁ (flipInBlock j B₂)
  let applyZ (φ : State9) : State9 := fun B₀ B₁ B₂ =>
    let bit := match b.val with
      | 0 => bitInBlock j B₀
      | 1 => bitInBlock j B₁
      | _ => bitInBlock j B₂
    if bit then -φ B₀ B₁ B₂ else φ B₀ B₁ B₂
  match E with
  | PauliErr.I => ψ
  | PauliErr.X => applyX ψ
  | PauliErr.Z => applyZ ψ
  | PauliErr.Y => fun B₀ B₁ B₂ => GaussInt.mulI (applyX (applyZ ψ) B₀ B₁ B₂)

/-- Stage 1 of Shor recovery: independent 3-qubit bit-flip recovery on each of the 3 blocks. -/
def shorStage1Extract (ψ : State9) : State3 :=
  let neigh (m : Bool) : List Block3 :=
    if m then [(true, true, true), (false, true, true), (true, false, true), (true, true, false)]
    else [(false, false, false), (true, false, false), (false, true, false), (false, false, true)]
  fun m₀ m₁ m₂ =>
    (neigh m₀).foldl (fun acc₀ B₀ =>
      (neigh m₁).foldl (fun acc₁ B₁ =>
        (neigh m₂).foldl (fun acc₂ B₂ => acc₂ + ψ B₀ B₁ B₂) acc₁) acc₀) GaussInt.zero

/-- Full 9-qubit Shor recovery: Stage 1 (intra-block bit-flip recovery) followed by
    Stage 2 (inter-block 3-qubit phase-flip recovery) and re-embedding into `{000, 111}^3`. -/
def recoverShor (ψ : State9) : State9 :=
  let logical3 := recoverPhaseFlip (shorStage1Extract ψ)
  fun B₀ B₁ B₂ =>
    if isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂ then
      logical3 B₀.1 B₁.1 B₂.1
    else GaussInt.zero

private theorem shorStage1_on_I (α β : GaussInt) :
    shorStage1Extract (encodeShor α β) = encodePhaseFlip α β := by
  funext m₀ m₁ m₂
  cases m₀ <;> cases m₁ <;> cases m₂ <;>
    simp [shorStage1Extract, encodeShor, isCodeBlock, gi_add_zero, gi_zero_add]

private theorem shorStage1_on_X (α β : GaussInt) (b j : Fin 3) :
    shorStage1Extract (applyPauli9 PauliErr.X b j (encodeShor α β)) = encodePhaseFlip α β := by
  revert b j
  apply fin3_cases <;> apply fin3_cases <;> (
    funext m₀ m₁ m₂
    cases m₀ <;> cases m₁ <;> cases m₂ <;>
      simp [shorStage1Extract, applyPauli9, flipInBlock, encodeShor, isCodeBlock, gi_add_zero, gi_zero_add])

private theorem gi_mulI_zero : GaussInt.mulI GaussInt.zero = GaussInt.zero := rfl
private theorem gi_neg_zero : -GaussInt.zero = GaussInt.zero := rfl

private theorem shorStage1_on_Z (α β : GaussInt) (b j : Fin 3) :
    shorStage1Extract (applyPauli9 PauliErr.Z b j (encodeShor α β)) =
    applyZ3 b (encodePhaseFlip α β) := by
  revert b j
  apply fin3_cases <;> apply fin3_cases <;> (
    funext m₀ m₁ m₂
    cases m₀ <;> cases m₁ <;> cases m₂ <;>
      simp [shorStage1Extract, applyPauli9, bitInBlock, applyZ3, encodeShor, isCodeBlock,
        gi_neg_zero, gi_add_zero, gi_zero_add])

private theorem shorStage1_on_Y (α β : GaussInt) (b j : Fin 3) :
    shorStage1Extract (applyPauli9 PauliErr.Y b j (encodeShor α β)) =
    fun m₀ m₁ m₂ => GaussInt.mulI (applyZ3 b (encodePhaseFlip α β) m₀ m₁ m₂) := by
  revert b j
  apply fin3_cases <;> apply fin3_cases <;> (
    funext m₀ m₁ m₂
    cases m₀ <;> cases m₁ <;> cases m₂ <;>
      simp [shorStage1Extract, applyPauli9, flipInBlock, bitInBlock, applyZ3, encodeShor,
        isCodeBlock, gi_mulI_zero, gi_neg_zero, gi_add_zero, gi_zero_add])

private theorem recoverPhaseFlip_mulI (ψ : State3) :
    recoverPhaseFlip (fun b₀ b₁ b₂ => GaussInt.mulI (ψ b₀ b₁ b₂)) =
    fun b₀ b₁ b₂ => GaussInt.mulI (recoverPhaseFlip ψ b₀ b₁ b₂) := by
  have gi_ext : ∀ x y : GaussInt, x.re = y.re → x.im = y.im → x = y := by
    intro ⟨_, _⟩ ⟨_, _⟩ hr hi; simp only [GaussInt.mk.injEq]; exact ⟨hr, hi⟩
  have hH : ∀ φ : State3,
      hadamard3 (fun b₀ b₁ b₂ => GaussInt.mulI (φ b₀ b₁ b₂)) =
      fun b₀ b₁ b₂ => GaussInt.mulI (hadamard3 φ b₀ b₁ b₂) := by
    intro φ; funext b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;> (
      apply gi_ext <;> (
        simp only [hadamard3, signBool, gi_add_def, gi_neg_def, GaussInt.mulI,
          Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        try omega))
  have hR : ∀ φ : State3,
      recoverBitFlip (fun b₀ b₁ b₂ => GaussInt.mulI (φ b₀ b₁ b₂)) =
      fun b₀ b₁ b₂ => GaussInt.mulI (recoverBitFlip φ b₀ b₁ b₂) := by
    intro φ; funext b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;> (
      apply gi_ext <;> (
        simp only [recoverBitFlip, gi_add_def, GaussInt.mulI, GaussInt.zero,
          and_self, and_false, false_and, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
        try omega))
  unfold recoverPhaseFlip
  rw [hH, hR, hH]

/-- **Theorem 199c (Shor's 9-Qubit Quantum Error-Correcting Code, 1995)**:
    For ANY logical state `(α, β)`, ANY single-qubit Pauli error `E ∈ {I, X, Z, Y}`, and
    ANY of the 9 physical qubits `(b, j) : Fin 3 × Fin 3`, Shor's two-stage recovery
    `recoverShor` restores `8 • encodeShor α β` exactly (up to the exact global phase `i`
    when `E = Y = i X Z`). -/
theorem shor_code_corrects_any_single_pauli (α β : GaussInt) (E : PauliErr) (b j : Fin 3) :
    recoverShor (applyPauli9 E b j (encodeShor α β)) =
      fun B₀ B₁ B₂ =>
        match E with
        | PauliErr.Y => GaussInt.mulI (GaussInt.smul 8 (encodeShor α β B₀ B₁ B₂))
        | _ => GaussInt.smul 8 (encodeShor α β B₀ B₁ B₂) := by
  obtain ⟨hPI, hPZ⟩ := phaseflip_code_corrects_any_single_Z α β
  cases E with
  | I =>
    unfold recoverShor
    simp only [applyPauli9]
    rw [shorStage1_on_I, hPI]
    funext B₀ B₁ B₂
    by_cases h : (isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂) = true
    · simp [encodeShor, h]
    · simp [encodeShor, h, GaussInt.smul, GaussInt.zero]
  | X =>
    unfold recoverShor
    rw [shorStage1_on_X, hPI]
    funext B₀ B₁ B₂
    by_cases h : (isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂) = true
    · simp [encodeShor, h]
    · simp [encodeShor, h, GaussInt.smul, GaussInt.zero]
  | Z =>
    unfold recoverShor
    rw [shorStage1_on_Z, hPZ b]
    funext B₀ B₁ B₂
    by_cases h : (isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂) = true
    · simp [encodeShor, h]
    · simp [encodeShor, h, GaussInt.smul, GaussInt.zero]
  | Y =>
    unfold recoverShor
    rw [shorStage1_on_Y, recoverPhaseFlip_mulI, hPZ b]
    funext B₀ B₁ B₂
    by_cases h : (isCodeBlock B₀ && isCodeBlock B₁ && isCodeBlock B₂) = true
    · simp [encodeShor, h]
    · simp [encodeShor, h, GaussInt.smul, GaussInt.mulI, GaussInt.zero]

#print axioms bitflip_code_corrects_any_single_X
#print axioms phaseflip_code_corrects_any_single_Z
#print axioms shor_code_corrects_any_single_pauli

end ComplexityTheory.QuantumErrorCorrectionShor
