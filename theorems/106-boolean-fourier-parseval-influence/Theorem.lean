/-
  Theorem 106: Fourier Analysis on the Boolean Cube — Parseval's Identity,
  Plancherel's Theorem & Total Influence Identity
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  We represent `n`-bit inputs `x : Fin n → Bool` and character masks `S : Fin n → Bool`,
  with Walsh character `χ_S(x) = ∏_{i < n} (-1)^{S(i) ∧ x(i)} ∈ {-1, +1}` and
  cleared-denominator Fourier coefficients `fhat f S = ∑_{x ∈ {0,1}^n} f(x) · χ_S(x)`.

  We prove:
    1. `walsh_orthogonality`:
         `∑_{x ∈ {0,1}^n} χ_S(x) · χ_T(x) = if S = T then 2^n else 0`.
    2. `plancherel_identity`:
         `∑_{S ∈ {0,1}^n} fhat(f, S) · fhat(g, S) = 2^n · ∑_{x ∈ {0,1}^n} f(x) · g(x)`.
    3. `parseval_identity` & `parseval_boolean`:
         `∑_S fhat(f, S)^2 = 2^n · ∑_x f(x)^2`, and `(2^n)^2` when `f(x)^2 = 1`.
    4. `coord_influence_fourier` & `total_influence_fourier`:
         `2^n · ∑_x (f(x) - f(x ⊕ e_i))^2 = 4 · ∑_{S : S i = true} fhat(f, S)^2`,
         and summing over `i < n`:
         `2^n · ∑_{i < n} ∑_x (f(x) - f(x ⊕ e_i))^2 = 4 · ∑_S |S| · fhat(f, S)^2`.
-/

namespace ComplexityTheory.BooleanFourier

/-- Integer sum of `f` over a list `l`. -/
def sumL {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

private theorem sumL_add {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_sub {α : Type} (l : List α) (f g : α → Int) :
    sumL l (fun x => f x - g x) = sumL l f - sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

private theorem sumL_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun x => c * f x) = c * sumL l f := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.mul_add]

private theorem sumL_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumL l (fun x => f x * c) = sumL l f * c := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.add_mul]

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

private theorem sumL_zero {α : Type} (l : List α) : sumL l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [sumL, ih]

private theorem sumL_const {α : Type} (l : List α) (c : Int) :
    sumL l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumL]
  | cons _ t ih =>
    simp only [sumL, ih, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

private theorem sumL_swap {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumL l1 (fun a => sumL l2 (fun b => f a b)) =
    sumL l2 (fun b => sumL l1 (fun a => f a b)) := by
  induction l1 with
  | nil => simp [sumL, sumL_zero]
  | cons a t ih => simp only [sumL, sumL_add, ih]

private theorem sumL_congr {α : Type} (l : List α) {f g : α → Int}
    (h : ∀ x ∈ l, f x = g x) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumL]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Extend a Boolean vector `x : Fin n → Bool` with head bit `b` at index `0`. -/
def consVec {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i =>
    match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Tail of a vector `x : Fin (n + 1) → Bool`. -/
def tailVec {n : Nat} (x : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Enumerate all `2^n` Boolean vectors `Fin n → Bool`. -/
def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allVecs, ih, Nat.pow_succ]; omega

/-- Walsh character `χ_S(x) = ∏_{i < n} (-1)^{S(i) ∧ x(i)} ∈ {-1, 1}`. -/
def chi : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Int
  | 0, _, _ => 1
  | _ + 1, S, x =>
    (if S ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩ then -1 else 1) *
    chi (tailVec S) (tailVec x)

/-- Hamming weight `|S|` of `S : Fin n → Bool`. -/
def weight {n : Nat} (S : Fin n → Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Flip coordinate `i` of `x : Fin n → Bool`. -/
def flipCoord {n : Nat} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j == i then !x j else x j

private theorem tailVec_consVec {n : Nat} (b : Bool) (x : Fin n → Bool) :
    tailVec (consVec b x) = x := by
  funext i; rfl

private theorem chi_consVec {n : Nat} (b : Bool) (S : Fin (n + 1) → Bool) (x : Fin n → Bool) :
    chi S (consVec b x) =
    (if S ⟨0, Nat.zero_lt_succ _⟩ && b then -1 else 1) * chi (tailVec S) x := by
  simp only [chi, consVec, tailVec_consVec]; rfl

private theorem chi_symm : ∀ {n : Nat} (S x : Fin n → Bool), chi S x = chi x S
  | 0, _, _ => rfl
  | _ + 1, S, x => by
    simp only [chi, Bool.and_comm, chi_symm (tailVec S) (tailVec x)]

/-- Theorem 1 (Walsh–Hadamard Orthogonality):
    For `S, T : Fin n → Bool`,
      `∑_{x ∈ {0,1}^n} χ_S(x) · χ_T(x) = if (∀ i, S i = T i) then 2^n else 0`. -/
theorem walsh_orthogonality : ∀ {n : Nat} (S T : Fin n → Bool),
    sumL (allVecs n) (fun x => chi S x * chi T x) =
    if (∀ i, S i = T i) then (2 ^ n : Int) else 0
  | 0, S, T => by
    have hall : ∀ i : Fin 0, S i = T i := fun i => Fin.elim0 i
    simp [allVecs, sumL, chi, hall]
  | n + 1, S, T => by
    simp only [allVecs, sumL_append, sumL_map]
    have hlow : sumL (allVecs n) (fun x => chi S (consVec false x) * chi T (consVec false x)) =
        sumL (allVecs n) (fun x => chi (tailVec S) x * chi (tailVec T) x) := by
      apply sumL_congr; intro x _
      simp [chi_consVec]
    have hhigh : sumL (allVecs n) (fun x => chi S (consVec true x) * chi T (consVec true x)) =
        (if S ⟨0, Nat.zero_lt_succ _⟩ = T ⟨0, Nat.zero_lt_succ _⟩ then (1 : Int) else -1) *
        sumL (allVecs n) (fun x => chi (tailVec S) x * chi (tailVec T) x) := by
      rw [← sumL_mul_left]
      apply sumL_congr; intro x _
      simp only [chi_consVec, Bool.and_true]
      cases S ⟨0, Nat.zero_lt_succ _⟩ <;> cases T ⟨0, Nat.zero_lt_succ _⟩ <;> simp <;>
        (try rw [Int.mul_neg, Int.neg_mul, Int.neg_neg]) <;>
        (try rw [Int.mul_neg]) <;>
        (try rw [Int.neg_mul]) <;> rfl
    rw [hlow, hhigh, walsh_orthogonality (tailVec S) (tailVec T)]
    by_cases htail : ∀ i : Fin n, tailVec S i = tailVec T i
    · by_cases h0 : S ⟨0, Nat.zero_lt_succ _⟩ = T ⟨0, Nat.zero_lt_succ _⟩
      · have hall : ∀ i : Fin (n + 1), S i = T i := by
          intro i
          rcases i with ⟨v, hv⟩
          cases v with
          | zero => exact h0
          | succ k => exact htail ⟨k, Nat.lt_of_succ_lt_succ hv⟩
        have h1 : (if ∀ i : Fin n, tailVec S i = tailVec T i then (2 ^ n : Int) else 0) = (2 ^ n : Int) := by
          split; rfl; exact absurd htail ‹_›
        have h2 : (if S ⟨0, Nat.zero_lt_succ _⟩ = T ⟨0, Nat.zero_lt_succ _⟩ then (1 : Int) else -1) = 1 := by
          split; rfl; exact absurd h0 ‹_›
        have h3 : (if ∀ i : Fin (n + 1), S i = T i then (2 ^ (n + 1) : Int) else 0) = (2 ^ (n + 1) : Int) := by
          split; rfl; exact absurd hall ‹_›
        rw [h1, h2, h3, Int.one_mul]
        have : (2 ^ (n + 1) : Int) = (2 ^ n : Int) + (2 ^ n : Int) := by
          have hn : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
          exact_mod_cast hn
        omega
      · have hnot : ¬ ∀ i : Fin (n + 1), S i = T i := fun hall => h0 (hall ⟨0, Nat.zero_lt_succ _⟩)
        have h1 : (if ∀ i : Fin n, tailVec S i = tailVec T i then (2 ^ n : Int) else 0) = (2 ^ n : Int) := by
          split; rfl; exact absurd htail ‹_›
        have h2 : (if S ⟨0, Nat.zero_lt_succ _⟩ = T ⟨0, Nat.zero_lt_succ _⟩ then (1 : Int) else -1) = -1 := by
          split; exact absurd ‹_› h0; rfl
        have h3 : (if ∀ i : Fin (n + 1), S i = T i then (2 ^ (n + 1) : Int) else 0) = 0 := by
          split; exact absurd ‹_› hnot; rfl
        rw [h1, h2, h3]
        omega
    · have hnot : ¬ ∀ i : Fin (n + 1), S i = T i := by
        intro hall; apply htail; intro i; exact hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have h1 : (if ∀ i : Fin n, tailVec S i = tailVec T i then (2 ^ n : Int) else 0) = 0 := by
        split; exact absurd ‹_› htail; rfl
      have h3 : (if ∀ i : Fin (n + 1), S i = T i then (2 ^ (n + 1) : Int) else 0) = 0 := by
        split; exact absurd ‹_› hnot; rfl
      rw [h1, h3, Int.mul_zero, Int.add_zero]

/-- Cleared-denominator Fourier coefficient: `fhat f S = ∑_{x ∈ {0,1}^n} f(x) · χ_S(x)`. -/
def fhat {n : Nat} (f : (Fin n → Bool) → Int) (S : Fin n → Bool) : Int :=
  sumL (allVecs n) (fun x => f x * chi S x)

/-- Delta collapse over `allVecs n`: `∑_{y ∈ {0,1}^n} (if ∀ i, x i = y i then h y else 0) = h x`. -/
private theorem sumL_delta : ∀ {n : Nat} (x : Fin n → Bool) (h : (Fin n → Bool) → Int),
    sumL (allVecs n) (fun y => if (∀ i, x i = y i) then h y else 0) = h x
  | 0, x, h => by
    have hall : ∀ i : Fin 0, x i = Fin.elim0 i := fun i => Fin.elim0 i
    have heq : (fun i : Fin 0 => Fin.elim0 i) = x := funext (fun i => Fin.elim0 i)
    simp only [allVecs, sumL, Int.add_zero]
    split
    · rw [heq]
    · exact absurd hall ‹_›
  | n + 1, x, h => by
    simp only [allVecs, sumL_append, sumL_map]
    cases hx0 : x ⟨0, Nat.zero_lt_succ _⟩ with
    | false =>
      have hzero : sumL (allVecs n) (fun y =>
          if (∀ i, x i = consVec true y i) then h (consVec true y) else 0) = 0 := by
        rw [sumL_congr (allVecs n) (g := fun _ => 0)]
        · exact sumL_zero (allVecs n)
        · intro y _
          split
          · rename_i hall; have := hall ⟨0, Nat.zero_lt_succ _⟩
            simp only [consVec] at this; rw [hx0] at this; cases this
          · rfl
      have hmatch : sumL (allVecs n) (fun y =>
          if (∀ i, x i = consVec false y i) then h (consVec false y) else 0) =
          sumL (allVecs n) (fun y =>
          if (∀ i, tailVec x i = y i) then h (consVec false y) else 0) := by
        apply sumL_congr; intro y _
        have hiff : (∀ i, x i = consVec false y i) ↔ (∀ i, tailVec x i = y i) := by
          constructor
          · intro hall i; exact hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          · intro htail i; rcases i with ⟨v, hv⟩; cases v with
            | zero => exact hx0
            | succ k => exact htail ⟨k, Nat.lt_of_succ_lt_succ hv⟩
        split <;> split
        · rfl
        · exact absurd (hiff.mp ‹_›) ‹_›
        · exact absurd (hiff.mpr ‹_›) ‹_›
        · rfl
      rw [hzero, Int.add_zero, hmatch, sumL_delta (tailVec x) (fun y => h (consVec false y))]
      congr 1
      funext i; rcases i with ⟨v, hv⟩; cases v with
      | zero => exact hx0.symm
      | succ k => rfl
    | true =>
      have hzero : sumL (allVecs n) (fun y =>
          if (∀ i, x i = consVec false y i) then h (consVec false y) else 0) = 0 := by
        rw [sumL_congr (allVecs n) (g := fun _ => 0)]
        · exact sumL_zero (allVecs n)
        · intro y _
          split
          · rename_i hall; have := hall ⟨0, Nat.zero_lt_succ _⟩
            simp only [consVec] at this; rw [hx0] at this; cases this
          · rfl
      have hmatch : sumL (allVecs n) (fun y =>
          if (∀ i, x i = consVec true y i) then h (consVec true y) else 0) =
          sumL (allVecs n) (fun y =>
          if (∀ i, tailVec x i = y i) then h (consVec true y) else 0) := by
        apply sumL_congr; intro y _
        have hiff : (∀ i, x i = consVec true y i) ↔ (∀ i, tailVec x i = y i) := by
          constructor
          · intro hall i; exact hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          · intro htail i; rcases i with ⟨v, hv⟩; cases v with
            | zero => exact hx0
            | succ k => exact htail ⟨k, Nat.lt_of_succ_lt_succ hv⟩
        by_cases ht : ∀ i, tailVec x i = y i
        · simp [ht, hiff.mpr ht]
        · have hf : ¬ ∀ i, x i = consVec true y i := fun ha => ht (hiff.mp ha)
          simp [ht, hf]
      rw [hzero, Int.zero_add, hmatch, sumL_delta (tailVec x) (fun y => h (consVec true y))]
      congr 1
      funext i; rcases i with ⟨v, hv⟩; cases v with
      | zero => exact hx0.symm
      | succ k => rfl

/-- Theorem 2 (Plancherel's Theorem):
    `∑_S fhat(f, S) · fhat(g, S) = 2^n · ∑_x f(x) · g(x)`. -/
theorem plancherel_identity {n : Nat} (f g : (Fin n → Bool) → Int) :
    sumL (allVecs n) (fun S => fhat f S * fhat g S) =
    (2 ^ n : Int) * sumL (allVecs n) (fun x => f x * g x) := by
  have h1 : sumL (allVecs n) (fun S => fhat f S * fhat g S) =
      sumL (allVecs n) (fun S =>
        sumL (allVecs n) (fun x => sumL (allVecs n) (fun y =>
          f x * g y * (chi S x * chi S y)))) := by
    apply sumL_congr; intro S _
    unfold fhat
    rw [← sumL_mul_right]
    apply sumL_congr; intro x _
    rw [← sumL_mul_left]
    apply sumL_congr; intro y _
    ac_rfl
  rw [h1, sumL_swap]
  have h2 : sumL (allVecs n) (fun x =>
      sumL (allVecs n) (fun S => sumL (allVecs n) (fun y => f x * g y * (chi S x * chi S y)))) =
      sumL (allVecs n) (fun x =>
        sumL (allVecs n) (fun y => f x * g y * sumL (allVecs n) (fun S => chi S x * chi S y))) := by
    apply sumL_congr; intro x _
    rw [sumL_swap]
    apply sumL_congr; intro y _
    rw [sumL_mul_left]
  rw [h2, ← sumL_mul_left]
  apply sumL_congr; intro x _
  have hinner : sumL (allVecs n) (fun y => f x * g y * sumL (allVecs n) (fun S => chi S x * chi S y)) =
      sumL (allVecs n) (fun y => if (∀ i, x i = y i) then f x * g y * (2 ^ n : Int) else 0) := by
    apply sumL_congr; intro y _
    have horth : sumL (allVecs n) (fun S => chi S x * chi S y) =
        if (∀ i, x i = y i) then (2 ^ n : Int) else 0 := by
      have heq : sumL (allVecs n) (fun S => chi S x * chi S y) =
          sumL (allVecs n) (fun S => chi x S * chi y S) :=
        sumL_congr _ (fun S _ => by rw [chi_symm S x, chi_symm S y])
      rw [heq]
      exact walsh_orthogonality x y
    rw [horth]
    split <;> simp
  rw [hinner, sumL_delta x (fun y => f x * g y * (2 ^ n : Int))]
  ac_rfl

/-- Theorem 3 (Parseval's Identity):
    `∑_S fhat(f, S)^2 = 2^n · ∑_x f(x)^2`. -/
theorem parseval_identity {n : Nat} (f : (Fin n → Bool) → Int) :
    sumL (allVecs n) (fun S => fhat f S * fhat f S) =
    (2 ^ n : Int) * sumL (allVecs n) (fun x => f x * f x) :=
  plancherel_identity f f

/-- Theorem 4 (Boolean Parseval Corollary):
    If `f(x)^2 = 1` for all `x`, then `∑_S fhat(f, S)^2 = (2^n)^2`. -/
theorem parseval_boolean {n : Nat} (f : (Fin n → Bool) → Int)
    (hbool : ∀ x, f x * f x = 1) :
    sumL (allVecs n) (fun S => fhat f S * fhat f S) = (2 ^ n : Int) * (2 ^ n : Int) := by
  rw [parseval_identity]
  have h1 : sumL (allVecs n) (fun x => f x * f x) = sumL (allVecs n) (fun _ => 1) :=
    sumL_congr _ (fun x _ => hbool x)
  rw [h1, sumL_const, allVecs_length, Int.mul_one]
  have hpow : ((2 ^ n : Nat) : Int) = (2 ^ n : Int) := by simp
  rw [hpow]

private theorem flipCoord_involution {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    flipCoord i (flipCoord i x) = x := by
  funext j
  unfold flipCoord
  cases (j == i) <;> simp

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
      have hbeq : ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin _) == ⟨k + 1, hk⟩) =
          (j == ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
        by_cases hjk : j.val = k
        · have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin _) = ⟨k + 1, hk⟩ := Fin.ext (show j.val + 1 = k + 1 by omega)
          have h2 : j = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := Fin.ext hjk
          rw [h1, h2]; simp
        · have h1 : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin _) ≠ ⟨k + 1, hk⟩ := by
            intro h; exact hjk (by have := congrArg Fin.val h; dsimp only at this; omega)
          have h2 : j ≠ ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
            intro h; exact hjk (congrArg Fin.val h)
          simp [beq_false_of_ne h1, beq_false_of_ne h2]
      rw [hbeq]
    rw [h0, htail, chi_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (tailVec S) (tailVec x)]
    have hSi : tailVec S ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = S ⟨k + 1, hk⟩ := rfl
    rw [hSi]
    ac_rfl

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

/-- Theorem 5 (Coordinate-`i` Influence Fourier Formula):
    `2^n · ∑_x (f(x) - f(x ⊕ e_i))^2 = 4 · ∑_{S : S i = true} fhat(f, S)^2`. -/
theorem coord_influence_fourier {n : Nat} (i : Fin n) (f : (Fin n → Bool) → Int) :
    (2 ^ n : Int) * sumL (allVecs n) (fun x => (f x - f (flipCoord i x)) * (f x - f (flipCoord i x))) =
    4 * sumL (allVecs n) (fun S => if S i then fhat f S * fhat f S else 0) := by
  let df : (Fin n → Bool) → Int := fun x => f x - f (flipCoord i x)
  rw [← parseval_identity df, ← sumL_mul_left]
  apply sumL_congr; intro S _
  have hdf : fhat df S = if S i then 2 * fhat f S else 0 := by
    unfold fhat df
    have hsplit : sumL (allVecs n) (fun x => (f x - f (flipCoord i x)) * chi S x) =
        sumL (allVecs n) (fun x => f x * chi S x) -
        sumL (allVecs n) (fun x => f (flipCoord i x) * chi S x) := by
      rw [← sumL_sub]; apply sumL_congr; intro x _; rw [Int.sub_mul]
    rw [hsplit]
    have hreidx : sumL (allVecs n) (fun x => f (flipCoord i x) * chi S x) =
        (if S i then -1 else 1) * sumL (allVecs n) (fun x => f x * chi S x) := by
      rw [← sumL_flipCoord i (fun x => f (flipCoord i x) * chi S x), ← sumL_mul_left]
      apply sumL_congr; intro x _
      rw [flipCoord_involution, chi_flipCoord i S x]; ac_rfl
    rw [hreidx]
    cases S i <;> simp <;> omega
  rw [hdf]
  cases S i with
  | true =>
    simp only [↓reduceIte]
    have : (2 : Int) * fhat f S * (2 * fhat f S) = 2 * 2 * (fhat f S * fhat f S) := by ac_rfl
    rw [this]; rfl
  | false => simp

/-- Theorem 6 (Total Influence Fourier Identity):
    `2^n · ∑_{i < n} ∑_x (f(x) - f(x ⊕ e_i))^2 = 4 · ∑_S |S| · fhat(f, S)^2`. -/
theorem total_influence_fourier {n : Nat} (f : (Fin n → Bool) → Int) :
    (2 ^ n : Int) * sumL (List.finRange n) (fun i =>
      sumL (allVecs n) (fun x => (f x - f (flipCoord i x)) * (f x - f (flipCoord i x)))) =
    4 * sumL (allVecs n) (fun S => (weight S : Int) * (fhat f S * fhat f S)) := by
  rw [← sumL_mul_left]
  have h1 : sumL (List.finRange n) (fun i =>
      (2 ^ n : Int) * sumL (allVecs n) (fun x => (f x - f (flipCoord i x)) * (f x - f (flipCoord i x)))) =
      sumL (List.finRange n) (fun i =>
        4 * sumL (allVecs n) (fun S => if S i then fhat f S * fhat f S else 0)) :=
    sumL_congr _ (fun i _ => coord_influence_fourier i f)
  rw [h1, sumL_mul_left, sumL_swap]
  congr 1
  apply sumL_congr; intro S _
  have hwt : ∀ (l : List (Fin n)) (c : Int),
      sumL l (fun i => if S i then c else 0) = ((l.filter S).length : Int) * c := by
    intro l c
    induction l with
    | nil => simp [sumL]
    | cons a t ih =>
      simp only [sumL, List.filter_cons, ih]
      cases S a with
      | true =>
        simp only [↓reduceIte, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        omega
      | false => simp
  exact hwt (List.finRange n) (fhat f S * fhat f S)

end ComplexityTheory.BooleanFourier

#print axioms ComplexityTheory.BooleanFourier.walsh_orthogonality
#print axioms ComplexityTheory.BooleanFourier.plancherel_identity
#print axioms ComplexityTheory.BooleanFourier.parseval_identity
#print axioms ComplexityTheory.BooleanFourier.parseval_boolean
#print axioms ComplexityTheory.BooleanFourier.coord_influence_fourier
#print axioms ComplexityTheory.BooleanFourier.total_influence_fourier
