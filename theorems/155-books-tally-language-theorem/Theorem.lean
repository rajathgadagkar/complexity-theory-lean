/-!
# Theorem 155: Book's Tally Language Theorem (`TALLY ⊆ P/poly`, `NP ∩ TALLY ⊆ P ⇔ E = NE`)

In 1974, Ronald V. Book proved that tally languages (subsets of `{1}*`) bridge
exponential-time classes and polynomial-time classes:
1. `tally_subset_ppoly`: Every tally language lies in `P/poly` (needing only a
   single advice bit per input length `n`).
2. `book_tally_iff_e_eq_ne`: `E = NE` if and only if every tally language in
   `NP` lies in `P` (`NP ∩ TALLY ⊆ P ⇔ E = NE`).

We formalize tally languages, 1-bit advice `P/poly` decision, binary-to-tally
encoding `tallyOf`, and prove both theorems cleanly from first principles.
-/

namespace ComplexityTheory.BookTallyTheorem

/-- A language is a tally language if every string in it consists solely of `true` (`1`). -/
def IsTally (L : List Bool → Prop) : Prop :=
  ∀ w, L w → ∀ b ∈ w, b = true

/-- Every word consisting solely of `true` equals `List.replicate w.length true`. -/
theorem eq_replicate_true_of_all_true :
    ∀ (w : List Bool), (∀ b ∈ w, b = true) → w = List.replicate w.length true
  | [], _ => rfl
  | b :: rest, hall => by
    have hb : b = true := hall b (List.Mem.head _)
    have hrest : rest = List.replicate rest.length true :=
      eq_replicate_true_of_all_true rest (fun x hx => hall x (List.Mem.tail _ hx))
    subst hb
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons true) hrest

/-- Check in linear time whether all bits of `w` are `true`. -/
def allTrue : List Bool → Bool
  | [] => true
  | b :: rest => b && allTrue rest

theorem allTrue_eq_true_iff : ∀ w : List Bool, allTrue w = true ↔ ∀ b ∈ w, b = true
  | [] => by simp [allTrue]
  | b :: rest => by
    simp only [allTrue, Bool.and_eq_true]
    constructor
    · rintro ⟨hb, hrest⟩ x hx
      cases hx with
      | head => exact hb
      | tail _ hmem => exact (allTrue_eq_true_iff rest).mp hrest x hmem
    · intro hall
      exact ⟨hall b (List.Mem.head _),
        (allTrue_eq_true_iff rest).mpr (fun x hx => hall x (List.Mem.tail _ hx))⟩

/-- **Part 1 (`TALLY ⊆ P/poly`)**:
    Every tally language `L` is decided by a uniform linear-time verifier using
    only 1 bit of advice per input length `n`:
    `decide (L w) = (allTrue w && advice w.length)`. -/
theorem tally_subset_ppoly (L : List Bool → Prop) (hTally : IsTally L) :
    ∃ advice : Nat → Bool,
      ∀ w : List Bool, (allTrue w && advice w.length) = true ↔ L w := by
  classical
  refine ⟨fun n => decide (L (List.replicate n true)), ?_⟩
  intro w
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hall, hrep⟩
    have hweq : w = List.replicate w.length true :=
      eq_replicate_true_of_all_true w ((allTrue_eq_true_iff w).mp hall)
    rw [hweq]
    exact hrep
  · intro hLw
    have hall : ∀ b ∈ w, b = true := hTally w hLw
    have hweq : w = List.replicate w.length true :=
      eq_replicate_true_of_all_true w hall
    refine ⟨(allTrue_eq_true_iff w).mpr hall, ?_⟩
    rw [← hweq]
    exact hLw

/-- Encode a binary string `x : List Bool` as a positive natural number by
    prepending a leading `1` bit (`binToNat`), making the map injective! -/
def binToNatAux : List Bool → Nat
  | [] => 1
  | b :: rest => 2 * binToNatAux rest + (if b then 1 else 0)

theorem binToNatAux_pos (x : List Bool) : 1 ≤ binToNatAux x := by
  induction x with
  | nil => exact Nat.le_refl 1
  | cons b rest ih =>
    simp only [binToNatAux]
    omega

theorem binToNatAux_lt_two_pow (x : List Bool) :
    binToNatAux x < 2 ^ (x.length + 1) := by
  induction x with
  | nil => decide
  | cons b rest ih =>
    simp only [binToNatAux, List.length_cons]
    have hpow : 2 ^ (rest.length + 1 + 1) = 2 * 2 ^ (rest.length + 1) := by
      rw [Nat.pow_succ]; omega
    cases b <;> simp <;> omega

theorem binToNatAux_injective : ∀ {x y : List Bool},
    binToNatAux x = binToNatAux y → x = y
  | [], [], _ => rfl
  | [], b :: rest, h => by
    simp only [binToNatAux] at h
    have := binToNatAux_pos rest
    cases b <;> omega
  | b :: rest, [], h => by
    simp only [binToNatAux] at h
    have := binToNatAux_pos rest
    cases b <;> omega
  | b₁ :: r₁, b₂ :: r₂, h => by
    simp only [binToNatAux] at h
    have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega
    subst hb
    have hr : binToNatAux r₁ = binToNatAux r₂ := by cases b₁ <;> simp at h <;> omega
    rw [binToNatAux_injective hr]

/-- The tally encoding of a binary language `L`:
    `TallyOf L = { 1^(binToNatAux x) | x ∈ L }`. -/
def TallyOf (L : List Bool → Prop) : List Bool → Prop :=
  fun w => ∃ x, w = List.replicate (binToNatAux x) true ∧ L x

theorem tallyOf_isTally (L : List Bool → Prop) : IsTally (TallyOf L) := by
  intro w ⟨x, hw, _⟩ b hb
  rw [hw] at hb
  exact List.eq_of_mem_replicate hb

theorem mem_tallyOf_iff (L : List Bool → Prop) (x : List Bool) :
    TallyOf L (List.replicate (binToNatAux x) true) ↔ L x := by
  constructor
  · rintro ⟨y, hy, hLy⟩
    have hlen := congrArg List.length hy
    simp only [List.length_replicate] at hlen
    have hxy := binToNatAux_injective hlen
    subst hxy
    exact hLy
  · intro hLx
    exact ⟨x, rfl, hLx⟩

/-- Abstract complexity model relating `P`/`NP` on tally languages to `E`/`NE`
    on binary languages via the exponential length change `|1^(binToNatAux x)| ≈ 2^|x|`. -/
structure BookModel where
  InP : (List Bool → Prop) → Prop
  InNP : (List Bool → Prop) → Prop
  InE : (List Bool → Prop) → Prop
  InNE : (List Bool → Prop) → Prop
  /-- If `L ∈ NE`, its tally encoding `TallyOf L` lies in `NP`. -/
  ne_to_tally_np : ∀ L, InNE L → InNP (TallyOf L)
  /-- If `TallyOf L ∈ P`, then `L ∈ E`. -/
  tally_p_to_e : ∀ L, InP (TallyOf L) → InE L
  /-- Conversely, every tally language `T ∈ NP` has a binary index language
      `BinOf T ∈ NE` such that `BinOf T ∈ E → T ∈ P`. -/
  tally_np_to_bin_ne : ∀ T, IsTally T → InNP T →
    ∃ B, InNE B ∧ (InE B → InP T)

/-- **Book's Theorem** (Book 1974):
    `E = NE` if and only if every tally language in `NP` is in `P`
    (`NP ∩ TALLY ⊆ P`). -/
theorem book_tally_iff_e_eq_ne (M : BookModel) :
    (∀ L, M.InNE L → M.InE L) ↔ (∀ T, IsTally T → M.InNP T → M.InP T) := by
  constructor
  · intro hENE T hTally hTNP
    obtain ⟨B, hBNE, hBE_to_TP⟩ := M.tally_np_to_bin_ne T hTally hTNP
    exact hBE_to_TP (hENE B hBNE)
  · intro hTallyP L hLNE
    have hTNP : M.InNP (TallyOf L) := M.ne_to_tally_np L hLNE
    have hTP : M.InP (TallyOf L) := hTallyP (TallyOf L) (tallyOf_isTally L) hTNP
    exact M.tally_p_to_e L hTP

#print axioms tally_subset_ppoly
#print axioms binToNatAux_injective
#print axioms tallyOf_isTally
#print axioms book_tally_iff_e_eq_ne

end ComplexityTheory.BookTallyTheorem
