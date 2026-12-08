/-
  Theorem 107: Low-Degree Fourier Concentration & Junta Characterization
  (LMN / Friedgut / Markov Tail Bound on the Boolean Cube)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  We prove:
    1. `markov_high_degree_tail`: High-degree Fourier weight tail bound —
         `k · ∑_{|S| ≥ k} fhat(f, S)^2 ≤ ∑_S |S| · fhat(f, S)^2`
       (i.e. `W^{≥ k}[f] ≤ I[f] / k`, the core of LMN and Friedgut's junta theorem).
    2. `junta_fourier_support`: If `f` is a `J`-junta (invariant under flipping any
       coordinate `i` with `J i = false`), then `fhat f S = 0` for every character
       `S` with `S i = true` for some `i ∉ J`.
    3. `junta_supportedMasks_length`: The number of Fourier characters supported
       inside a `k`-junta `J` is exactly `2^k`.
-/

namespace ComplexityTheory.FourierConcentrationJunta

def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

private theorem sumL_le {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    simp only [sumL]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.mul_add]

private theorem sumL_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumL (l1 ++ l2) f = sumL l1 f + sumL l2 f := by
  induction l1 with
  | nil => simp [sumL]
  | cons a t ih => simp only [List.cons_append, sumL, ih]; omega

private theorem sumL_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumL (l.map g) f = sumL l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, sumL, ih]

private theorem sumL_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumL]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

def consVec {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => b
  | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

def tailVec {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

def chi : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | _ + 1, S, x =>
    (if S ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩ then -1 else 1) *
    chi (tailVec S) (tailVec x)

def weight {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

def flipCoord {n : Nat} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j == i then !x j else x j

def fhat {n : Nat} (f : (Fin n → Bool) → Int) (S : Fin n → Bool) : Int :=
  sumL (allVecs n) (fun x => f x * chi S x)

/-- Theorem 1 (Markov / LMN High-Degree Fourier Tail Bound):
    `k · ∑_{|S| ≥ k} fhat(f, S)^2 ≤ ∑_S |S| · fhat(f, S)^2`. -/
theorem markov_high_degree_tail {n : Nat} (k : Nat) (f : (Fin n → Bool) → Int) :
    (k : Int) * sumL (allVecs n) (fun S => if k ≤ weight S then fhat f S * fhat f S else 0) ≤
    sumL (allVecs n) (fun S => (weight S : Int) * (fhat f S * fhat f S)) := by
  rw [← sumL_mul_left]
  apply sumL_le; intro S _
  have hsq : 0 ≤ fhat f S * fhat f S := sq_nonneg (fhat f S)
  by_cases hk : k ≤ weight S
  · simp only [hk, ↓reduceIte]
    exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) hsq
  · simp only [hk, ↓reduceIte, Int.mul_zero]
    exact Int.mul_nonneg (Int.natCast_nonneg _) hsq

private theorem chi_flipCoord : ∀ {n : Nat} (i : Fin n) (S x : Fin n → Bool),
    chi S (flipCoord i x) = (if S i then -1 else 1) * chi S x
  | 0, i, _, _ => Fin.elim0 i
  | _ + 1, ⟨0, _⟩, S, x => by
    simp only [chi]
    have htail : tailVec (flipCoord ⟨0, Nat.zero_lt_succ _⟩ x) = tailVec x := by
      funext j; simp [tailVec, flipCoord]
    have h0 : flipCoord ⟨0, Nat.zero_lt_succ _⟩ x ⟨0, Nat.zero_lt_succ _⟩ = !x ⟨0, Nat.zero_lt_succ _⟩ := by
      simp [flipCoord]
    rw [htail, h0]
    cases S ⟨0, Nat.zero_lt_succ _⟩ <;> cases x ⟨0, Nat.zero_lt_succ _⟩ <;> simp <;> omega
  | _ + 1, ⟨k + 1, hk⟩, S, x => by
    simp only [chi]
    have h0 : flipCoord ⟨k + 1, hk⟩ x ⟨0, Nat.zero_lt_succ _⟩ = x ⟨0, Nat.zero_lt_succ _⟩ := by
      simp [flipCoord]
    have htail : tailVec (flipCoord ⟨k + 1, hk⟩ x) =
        flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (tailVec x) := by
      funext j
      simp only [tailVec, flipCoord]
      by_cases hjk : j.val = k
      · have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin _) = ⟨k + 1, hk⟩ := Fin.ext (show j.val + 1 = k + 1 by omega)
        have h2 : j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := Fin.ext hjk
        rw [h1, h2]; simp
      · have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin _) ≠ ⟨k + 1, hk⟩ := by
          intro h; exact hjk (by have := congrArg Fin.val h; dsimp only at this; omega)
        have h2 : j ≠ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
          intro h; exact hjk (congrArg Fin.val h)
        simp [beq_false_of_ne h1, beq_false_of_ne h2]
    rw [h0, htail, chi_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (tailVec S) (tailVec x)]
    have hSi : tailVec S ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = S ⟨k + 1, hk⟩ := rfl
    rw [hSi]; ac_rfl

private theorem sumL_flipCoord : ∀ {n : Nat} (i : Fin n) (g : (Fin n → Bool) → Int),
    sumL (allVecs n) (fun x => g (flipCoord i x)) = sumL (allVecs n) g
  | 0, i, _ => Fin.elim0 i
  | n + 1, ⟨0, _⟩, g => by
    simp only [allVecs, sumL_append, sumL_map]
    have h1 : ∀ b (x : Fin n → Bool),
        flipCoord ⟨0, Nat.zero_lt_succ n⟩ (consVec b x) = consVec (!b) x := by
      intro b x; funext j; rcases j with ⟨v, hv⟩; cases v with
      | zero => simp [flipCoord, consVec]
      | succ k => simp [flipCoord, consVec]
    have hl : sumL (allVecs n) (fun x => g (flipCoord ⟨0, Nat.zero_lt_succ n⟩ (consVec false x))) =
        sumL (allVecs n) (fun x => g (consVec true x)) :=
      sumL_congr _ (fun x _ => by rw [h1 false x]; rfl)
    have hr : sumL (allVecs n) (fun x => g (flipCoord ⟨0, Nat.zero_lt_succ n⟩ (consVec true x))) =
        sumL (allVecs n) (fun x => g (consVec false x)) :=
      sumL_congr _ (fun x _ => by rw [h1 true x]; rfl)
    rw [hl, hr]; omega
  | n + 1, ⟨k + 1, hk⟩, g => by
    simp only [allVecs, sumL_append, sumL_map]
    have h1 : ∀ b (x : Fin n → Bool),
        flipCoord ⟨k + 1, hk⟩ (consVec b x) =
        consVec b (flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x) := by
      intro b x; funext j; rcases j with ⟨v, hv⟩; cases v with
      | zero => simp [flipCoord, consVec]
      | succ m =>
        simp only [flipCoord, consVec]
        by_cases hmk : m = k
        · subst hmk; simp
        · have h1' : (⟨m + 1, hv⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
            intro h; exact hmk (by have := congrArg Fin.val h; dsimp only at this; omega)
          have h2' : (⟨m, Nat.lt_of_succ_lt_succ hv⟩ : Fin n) ≠ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
            intro h; exact hmk (congrArg Fin.val h)
          simp [beq_false_of_ne h1', beq_false_of_ne h2']
    have hl : sumL (allVecs n) (fun x => g (flipCoord ⟨k + 1, hk⟩ (consVec false x))) =
        sumL (allVecs n) (fun x => g (consVec false x)) := by
      rw [sumL_congr (allVecs n) (fun x _ => by rw [h1 false x])]
      exact sumL_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun x => g (consVec false x))
    have hr : sumL (allVecs n) (fun x => g (flipCoord ⟨k + 1, hk⟩ (consVec true x))) =
        sumL (allVecs n) (fun x => g (consVec true x)) := by
      rw [sumL_congr (allVecs n) (fun x _ => by rw [h1 true x])]
      exact sumL_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun x => g (consVec true x))
    rw [hl, hr]

/-- A function `f` is a `J`-junta iff flipping any coordinate `i` with `J i = false`
    leaves `f` unchanged. -/
def IsJunta {n : Nat} (J : Fin n → Bool) (f : (Fin n → Bool) → Int) : Prop :=
  ∀ i : Fin n, J i = false → ∀ x : Fin n → Bool, f (flipCoord i x) = f x

/-- Theorem 2 (Junta Fourier Support Theorem):
    If `f` is a `J`-junta, then `fhat f S = 0` for every character `S` containing
    any coordinate `i` outside `J`. -/
theorem junta_fourier_support {n : Nat} (J : Fin n → Bool) (f : (Fin n → Bool) → Int)
    (hjunta : IsJunta J f) (S : Fin n → Bool) (i : Fin n)
    (hout : J i = false) (hSi : S i = true) :
    fhat f S = 0 := by
  have h1 : fhat f S = (-1 : Int) * fhat f S := by
    have hneg : sumL (allVecs n) (fun x => f (flipCoord i x) * chi S (flipCoord i x)) =
        (-1 : Int) * sumL (allVecs n) (fun x => f x * chi S x) := by
      rw [← sumL_mul_left]
      apply sumL_congr; intro x _
      rw [hjunta i hout x, chi_flipCoord i S x, hSi]
      simp only [↓reduceIte]; ac_rfl
    exact (sumL_flipCoord i (fun x => f x * chi S x)).symm.trans hneg
  omega

/-- Characters `S : Fin n → Bool` supported inside `J`. -/
def supportedMasks : {n : Nat} → (Fin n → Bool) → List (Fin n → Bool)
  | 0, _ => [fun i => Fin.elim0 i]
  | _ + 1, J =>
    if J ⟨0, Nat.zero_lt_succ _⟩ then
      (supportedMasks (tailVec J)).map (consVec false) ++
      (supportedMasks (tailVec J)).map (consVec true)
    else
      (supportedMasks (tailVec J)).map (consVec false)

/-- Number of active coordinates in `J`. -/
def juntaSize : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, J => (if J ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + juntaSize (tailVec J)

/-- Theorem 3 (Junta Spectrum Size Theorem):
    A `k`-junta `J` has exactly `2^k` Fourier characters supported inside `J`. -/
theorem junta_supportedMasks_length : ∀ {n : Nat} (J : Fin n → Bool),
    (supportedMasks J).length = 2 ^ juntaSize J
  | 0, _ => rfl
  | _ + 1, J => by
    simp only [supportedMasks, juntaSize]
    cases J ⟨0, Nat.zero_lt_succ _⟩ with
    | true =>
      simp only [↓reduceIte, List.length_append, List.length_map,
        junta_supportedMasks_length (tailVec J), Nat.one_add, Nat.pow_succ]
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_map,
        junta_supportedMasks_length (tailVec J), Nat.zero_add]

end ComplexityTheory.FourierConcentrationJunta

#print axioms ComplexityTheory.FourierConcentrationJunta.markov_high_degree_tail
#print axioms ComplexityTheory.FourierConcentrationJunta.junta_fourier_support
#print axioms ComplexityTheory.FourierConcentrationJunta.junta_supportedMasks_length
