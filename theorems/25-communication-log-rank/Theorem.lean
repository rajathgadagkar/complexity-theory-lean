/-!
# Deterministic Communication Complexity: The Log-Rank Lower Bound (Mehlhorn–Schmidt, 1982)

Zero-dependency Lean 4 formalization of the Mehlhorn–Schmidt Log-Rank Lower
Bound (1982) over an arbitrary field `F`:

  For every deterministic two-party communication protocol `P` computing
  `f : X → Y → Bool`, the communication matrix `M_f` over `F` admits a
  rank-`oneLeaves(P)` factorization:
    `rank_F(M_f) ≤ oneLeaves(P) ≤ leaves(P) ≤ 2^(depth(P))`.

  In particular, if `M_f` has no factorization of rank `< R`, then
    `R ≤ 2^(depth(P))` (i.e., `D(f) ≥ ⌈log₂ rank_F(M_f)⌉`).

Core verified components:
1. **Matrix Factorization Rank over an Arbitrary Field `F` (`HasRankLe`)**:
   `M x y = ∑_{k < r} U x k · V y k`.
2. **Mehlhorn–Schmidt Decomposition (`protocol_hasRankLe_oneLeaves`, `log_rank_lower_bound`)**:
   Every deterministic protocol `P` computing `f` yields a rank-`P.oneLeaves`
   factorization of `commMat f`, with `P.oneLeaves ≤ P.leaves ≤ 2 ^ P.depth`.
3. **Full Rank of the Identity Matrix (`identity_not_rank_lt`)**:
   Constructive Gaussian-elimination / Schur-complement induction proves that
   the `N × N` identity matrix over *any* field `F` has no factorization of
   rank `r < N`.
4. **Application to Equality (`eq_log_rank_lower_bound`)**:
   Every deterministic protocol computing `EQ_n` on `n`-bit inputs has depth `≥ n`.
-/

namespace ComplexityTheory.CommunicationLogRank

/-! ## 1. Field Abstraction and Finite Field Sums -/

/-- A field `F` with explicit algebraic laws. -/
class Field (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

section FieldTheory

variable {F : Type} [Field F]

instance : Std.Associative (Field.add (F := F)) := ⟨Field.add_assoc⟩
instance : Std.Commutative (Field.add (F := F)) := ⟨Field.add_comm⟩
instance : Std.Associative (Field.mul (F := F)) := ⟨Field.mul_assoc⟩
instance : Std.Commutative (Field.mul (F := F)) := ⟨Field.mul_comm⟩

local notation "𝟘" => (Field.zero : F)
local notation "𝟙" => (Field.one : F)
local infixl:65 " ⊞ " => Field.add
local infixl:70 " ⊠ " => Field.mul
local prefix:75 "⊖" => Field.neg

private theorem add_zero (a : F) : a ⊞ 𝟘 = a := by
  rw [Field.add_comm, Field.zero_add]

private theorem add_right_neg (a : F) : a ⊞ ⊖a = 𝟘 := by
  rw [Field.add_comm, Field.add_left_neg]

private theorem mul_one (a : F) : a ⊠ 𝟙 = a := by
  rw [Field.mul_comm, Field.one_mul]

private theorem right_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

private theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have := congrArg (fun x => (⊖a) ⊞ x) h
  rw [← Field.add_assoc, Field.add_left_neg, Field.zero_add,
      ← Field.add_assoc, Field.add_left_neg, Field.zero_add] at this
  exact this

private theorem mul_zero (a : F) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← Field.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

private theorem zero_mul (a : F) : 𝟘 ⊠ a = 𝟘 := by
  rw [Field.mul_comm, mul_zero]

private theorem mul_neg (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  apply add_left_cancel (a := a ⊠ b)
  rw [← Field.left_distrib, add_right_neg, mul_zero, add_right_neg]

private theorem neg_mul (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [Field.mul_comm, mul_neg, Field.mul_comm]

/-- Sum of `g k` for `k = 0, ..., r - 1` (recursive from the right so `r₁ + (r₂ + 1)` splits cleanly). -/
def finSum : {r : Nat} → (Fin r → F) → F
  | 0, _ => 𝟘
  | r + 1, g => finSum (fun k : Fin r => g k.castSucc) ⊞ g (Fin.last r)

theorem finSum_zero {r : Nat} : finSum (r := r) (fun _ => 𝟘) = 𝟘 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [finSum, ih, add_zero]

theorem finSum_congr {r : Nat} {g h : Fin r → F} (heq : ∀ k, g k = h k) :
    finSum g = finSum h := by
  have : g = h := funext heq
  rw [this]

theorem finSum_add {r : Nat} (g h : Fin r → F) :
    finSum (fun k => g k ⊞ h k) = finSum g ⊞ finSum h := by
  induction r with
  | zero => simp [finSum, add_zero]
  | succ r ih =>
    simp only [finSum, ih]
    ac_rfl

theorem finSum_mul_left {r : Nat} (c : F) (g : Fin r → F) :
    finSum (fun k => c ⊠ g k) = c ⊠ finSum g := by
  induction r with
  | zero => simp [finSum, mul_zero]
  | succ r ih =>
    simp only [finSum, ih, Field.left_distrib]

theorem finSum_split {r₁ : Nat} : ∀ {r₂ : Nat} (g : Fin (r₁ + r₂) → F),
    finSum g =
    finSum (fun k : Fin r₁ => g ⟨k.val, by omega⟩) ⊞
    finSum (fun k : Fin r₂ => g ⟨r₁ + k.val, by omega⟩)
  | 0, g => by
    simp only [finSum, add_zero]
    apply finSum_congr; intro ⟨v, hv⟩; rfl
  | r₂ + 1, g => by
    change finSum (fun k : Fin (r₁ + r₂) => g k.castSucc) ⊞ g (Fin.last (r₁ + r₂)) = _
    rw [finSum_split (r₂ := r₂) (fun k : Fin (r₁ + r₂) => g k.castSucc)]
    simp only [finSum, Fin.castSucc, Fin.last]
    ac_rfl

/-- Pull out index `k₀ : Fin (r + 1)` from `finSum` and sum over the remaining `r` indices. -/
private def skipIdx {r : Nat} (k₀ : Fin (r + 1)) (k : Fin r) : Fin (r + 1) :=
  if k.val < k₀.val then k.castSucc else k.succ

theorem finSum_skip {r : Nat} (k₀ : Fin (r + 1)) (g : Fin (r + 1) → F) :
    finSum g = g k₀ ⊞ finSum (fun k : Fin r => g (skipIdx k₀ k)) := by
  induction r with
  | zero =>
    have hk0 : k₀ = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hk0
    simp [finSum, Field.zero_add, add_zero]
  | succ r ih =>
    by_cases hlast : k₀.val = r + 1
    · have hk0 : k₀ = Fin.last (r + 1) := Fin.ext hlast
      subst hk0
      change finSum (fun k : Fin (r + 1) => g k.castSucc) ⊞ g (Fin.last (r + 1)) =
        g (Fin.last (r + 1)) ⊞ finSum (fun k : Fin (r + 1) => g (skipIdx (Fin.last (r + 1)) k))
      have hskip : ∀ k : Fin (r + 1), skipIdx (Fin.last (r + 1)) k = k.castSucc := by
        intro k
        simp only [skipIdx, Fin.last, k.isLt, ↓reduceIte]
      rw [finSum_congr (fun k => congrArg g (hskip k)), Field.add_comm]
    · have hk0_lt : k₀.val < r + 1 := by omega
      let k₀' : Fin (r + 1) := ⟨k₀.val, hk0_lt⟩
      have hk0_eq : k₀'.castSucc = k₀ := Fin.ext rfl
      change finSum (fun k : Fin (r + 1) => g k.castSucc) ⊞ g (Fin.last (r + 1)) =
        g k₀ ⊞ (finSum (fun k : Fin r => g (skipIdx k₀ k.castSucc)) ⊞ g (skipIdx k₀ (Fin.last r)))
      rw [ih k₀' (fun k : Fin (r + 1) => g k.castSucc), hk0_eq]
      have hlast_skip : skipIdx k₀ (Fin.last r) = Fin.last (r + 1) := by
        simp only [skipIdx, Fin.last]
        by_cases hlt : r < k₀.val
        · omega
        · simp only [hlt, ↓reduceIte]; exact Fin.ext rfl
      have hcast_skip : ∀ k : Fin r,
          skipIdx k₀ k.castSucc = (skipIdx k₀' k).castSucc := by
        intro k
        simp only [skipIdx, k₀', Fin.castSucc]
        by_cases hlt : k.val < k₀.val
        · simp [hlt]
        · simp [hlt]; exact Fin.ext rfl
      rw [hlast_skip, finSum_congr (fun k => congrArg g (hcast_skip k))]
      ac_rfl

/-! ## 2. Factorization Rank and Deterministic Communication Protocols -/

/-- Matrix `M : X → Y → F` has rank `≤ r` over `F` if it is a sum of `r` outer products. -/
def HasRankLe {X Y : Type} (M : X → Y → F) (r : Nat) : Prop :=
  ∃ (U : X → Fin r → F) (V : Y → Fin r → F),
    ∀ x y, M x y = finSum (fun k => U x k ⊠ V y k)

/-- Communication matrix `M_f : X → Y → F` of a Boolean function `f : X → Y → Bool`. -/
def commMat {X Y : Type} (f : X → Y → Bool) : X → Y → F :=
  fun x y => if f x y then 𝟙 else 𝟘

/-- Deterministic two-party communication protocol tree. -/
inductive Protocol (X Y : Type) : Type where
  | leaf  : Bool → Protocol X Y
  | alice : (X → Bool) → Protocol X Y → Protocol X Y → Protocol X Y
  | bob   : (Y → Bool) → Protocol X Y → Protocol X Y → Protocol X Y

def Protocol.eval {X Y : Type} : Protocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .alice s p0 p1, x, y => if s x then p1.eval x y else p0.eval x y
  | .bob s p0 p1, x, y => if s y then p1.eval x y else p0.eval x y

def Protocol.depth {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 0
  | .alice _ p0 p1 => max p0.depth p1.depth + 1
  | .bob _ p0 p1 => max p0.depth p1.depth + 1

def Protocol.leaves {X Y : Type} : Protocol X Y → Nat
  | .leaf _ => 1
  | .alice _ p0 p1 => p0.leaves + p1.leaves
  | .bob _ p0 p1 => p0.leaves + p1.leaves

def Protocol.oneLeaves {X Y : Type} : Protocol X Y → Nat
  | .leaf true => 1
  | .leaf false => 0
  | .alice _ p0 p1 => p0.oneLeaves + p1.oneLeaves
  | .bob _ p0 p1 => p0.oneLeaves + p1.oneLeaves

theorem Protocol.oneLeaves_le_leaves {X Y : Type} :
    ∀ (P : Protocol X Y), P.oneLeaves ≤ P.leaves
  | .leaf true => Nat.le_refl 1
  | .leaf false => Nat.zero_le 1
  | .alice _ p0 p1 =>
    Nat.add_le_add (Protocol.oneLeaves_le_leaves p0) (Protocol.oneLeaves_le_leaves p1)
  | .bob _ p0 p1 =>
    Nat.add_le_add (Protocol.oneLeaves_le_leaves p0) (Protocol.oneLeaves_le_leaves p1)

theorem Protocol.leaves_le_two_pow_depth {X Y : Type} :
    ∀ (P : Protocol X Y), P.leaves ≤ 2 ^ P.depth
  | .leaf _ => Nat.le_refl 1
  | .alice _ p0 p1 => by
    have h0 := Nat.le_trans (Protocol.leaves_le_two_pow_depth p0)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left p0.depth p1.depth))
    have h1 := Nat.le_trans (Protocol.leaves_le_two_pow_depth p1)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right p0.depth p1.depth))
    simp only [Protocol.leaves, Protocol.depth, Nat.pow_succ, Nat.mul_two]
    omega
  | .bob _ p0 p1 => by
    have h0 := Nat.le_trans (Protocol.leaves_le_two_pow_depth p0)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left p0.depth p1.depth))
    have h1 := Nat.le_trans (Protocol.leaves_le_two_pow_depth p1)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right p0.depth p1.depth))
    simp only [Protocol.leaves, Protocol.depth, Nat.pow_succ, Nat.mul_two]
    omega

/-- **Mehlhorn–Schmidt Protocol Factorization (1982)**:
    For every deterministic protocol `P`, the communication matrix of `P.eval` over `F`
    has rank at most `P.oneLeaves`. -/
theorem protocol_hasRankLe_oneLeaves {X Y : Type} (P : Protocol X Y) :
    HasRankLe (F := F) (commMat P.eval) P.oneLeaves := by
  induction P with
  | leaf b =>
    cases b
    · refine ⟨fun _ k => Fin.elim0 k, fun _ k => Fin.elim0 k, fun x y => ?_⟩
      rfl
    · refine ⟨fun _ _ => 𝟙, fun _ _ => 𝟙, fun x y => ?_⟩
      change 𝟙 = finSum (r := 1) (fun _ => 𝟙 ⊠ 𝟙)
      simp [finSum, Field.zero_add, mul_one]
  | alice s p0 p1 ih0 ih1 =>
    rcases ih0 with ⟨U0, V0, h0⟩
    rcases ih1 with ⟨U1, V1, h1⟩
    let r0 := p0.oneLeaves
    let r1 := p1.oneLeaves
    let U : X → Fin (r0 + r1) → F := fun x k =>
      if hk : k.val < r0 then
        if s x then 𝟘 else U0 x ⟨k.val, hk⟩
      else
        if s x then U1 x ⟨k.val - r0, by omega⟩ else 𝟘
    let V : Y → Fin (r0 + r1) → F := fun y k =>
      if hk : k.val < r0 then V0 y ⟨k.val, hk⟩ else V1 y ⟨k.val - r0, by omega⟩
    refine ⟨U, V, fun x y => ?_⟩
    change commMat (Protocol.alice s p0 p1).eval x y =
      finSum (r := r0 + r1) (fun k => U x k ⊠ V y k)
    rw [finSum_split (r₁ := r0) (r₂ := r1)]
    have hleft :
        finSum (fun k : Fin r0 => U x ⟨k.val, by omega⟩ ⊠ V y ⟨k.val, by omega⟩) =
        if s x then 𝟘 else commMat p0.eval x y := by
      cases hsx : s x
      · simp only [Bool.false_eq_true, ↓reduceIte, h0 x y]
        apply finSum_congr; intro ⟨v, hv⟩
        simp [U, V, hv, hsx]
      · simp only [↓reduceIte]
        rw [← finSum_zero (r := r0)]
        apply finSum_congr; intro ⟨v, hv⟩
        simp [U, V, hv, hsx, zero_mul]
    have hright :
        finSum (fun k : Fin r1 => U x ⟨r0 + k.val, by omega⟩ ⊠ V y ⟨r0 + k.val, by omega⟩) =
        if s x then commMat p1.eval x y else 𝟘 := by
      cases hsx : s x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← finSum_zero (r := r1)]
        apply finSum_congr; intro ⟨v, hv⟩
        have hnot : ¬ (r0 + v < r0) := by omega
        simp [U, V, hnot, hsx, zero_mul]
      · simp only [↓reduceIte, h1 x y]
        apply finSum_congr; intro ⟨v, hv⟩
        have hnot : ¬ (r0 + v < r0) := by omega
        have hsub : r0 + v - r0 = v := by omega
        simp [U, V, hnot, hsub, hsx]
    rw [hleft, hright]
    cases hsx : s x <;> simp [commMat, Protocol.eval, hsx, add_zero, Field.zero_add]
  | bob s p0 p1 ih0 ih1 =>
    rcases ih0 with ⟨U0, V0, h0⟩
    rcases ih1 with ⟨U1, V1, h1⟩
    let r0 := p0.oneLeaves
    let r1 := p1.oneLeaves
    let U : X → Fin (r0 + r1) → F := fun x k =>
      if hk : k.val < r0 then U0 x ⟨k.val, hk⟩ else U1 x ⟨k.val - r0, by omega⟩
    let V : Y → Fin (r0 + r1) → F := fun y k =>
      if hk : k.val < r0 then
        if s y then 𝟘 else V0 y ⟨k.val, hk⟩
      else
        if s y then V1 y ⟨k.val - r0, by omega⟩ else 𝟘
    refine ⟨U, V, fun x y => ?_⟩
    change commMat (Protocol.bob s p0 p1).eval x y =
      finSum (r := r0 + r1) (fun k => U x k ⊠ V y k)
    rw [finSum_split (r₁ := r0) (r₂ := r1)]
    have hleft :
        finSum (fun k : Fin r0 => U x ⟨k.val, by omega⟩ ⊠ V y ⟨k.val, by omega⟩) =
        if s y then 𝟘 else commMat p0.eval x y := by
      cases hsy : s y
      · simp only [Bool.false_eq_true, ↓reduceIte, h0 x y]
        apply finSum_congr; intro ⟨v, hv⟩
        simp [U, V, hv, hsy]
      · simp only [↓reduceIte]
        rw [← finSum_zero (r := r0)]
        apply finSum_congr; intro ⟨v, hv⟩
        simp [U, V, hv, hsy, mul_zero]
    have hright :
        finSum (fun k : Fin r1 => U x ⟨r0 + k.val, by omega⟩ ⊠ V y ⟨r0 + k.val, by omega⟩) =
        if s y then commMat p1.eval x y else 𝟘 := by
      cases hsy : s y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← finSum_zero (r := r1)]
        apply finSum_congr; intro ⟨v, hv⟩
        have hnot : ¬ (r0 + v < r0) := by omega
        simp [U, V, hnot, hsy, mul_zero]
      · simp only [↓reduceIte, h1 x y]
        apply finSum_congr; intro ⟨v, hv⟩
        have hnot : ¬ (r0 + v < r0) := by omega
        have hsub : r0 + v - r0 = v := by omega
        simp [U, V, hnot, hsub, hsy]
    rw [hleft, hright]
    cases hsy : s y <;> simp [commMat, Protocol.eval, hsy, add_zero, Field.zero_add]

/-- **Mehlhorn–Schmidt Log-Rank Lower Bound (1982)**:
    If `commMat f` over `F` has no factorization of rank `< R`, then every
    deterministic protocol `P` computing `f` satisfies `R ≤ P.oneLeaves ≤ 2 ^ P.depth`. -/
theorem log_rank_lower_bound {X Y : Type} {f : X → Y → Bool} {R : Nat}
    (hrank : ∀ r < R, ¬ HasRankLe (F := F) (commMat f) r)
    (P : Protocol X Y) (hcomp : ∀ x y, P.eval x y = f x y) :
    R ≤ 2 ^ P.depth := by
  have hmat : commMat (F := F) P.eval = commMat f := by
    funext x y; simp [commMat, hcomp x y]
  have hfac : HasRankLe (F := F) (commMat f) P.oneLeaves := by
    rw [← hmat]; exact protocol_hasRankLe_oneLeaves P
  have hRle : R ≤ P.oneLeaves := by
    apply Classical.byContradiction
    intro hgt
    exact hrank P.oneLeaves (by omega) hfac
  exact Nat.le_trans hRle
    (Nat.le_trans (Protocol.oneLeaves_le_leaves P) (Protocol.leaves_le_two_pow_depth P))

/-! ## 3. Full Rank of the Identity Matrix & Application to `EQ_n` -/

/-- The `N × N` identity matrix over `F`. -/
def idMat (N : Nat) : Fin N → Fin N → F :=
  fun i j => if i = j then 𝟙 else 𝟘

/-- **Gaussian-Elimination Full-Rank Theorem**:
    Over *any* field `F`, the `N × N` identity matrix has no factorization of rank `r < N`. -/
theorem identity_not_rank_lt : ∀ (N r : Nat), r < N → ¬ HasRankLe (F := F) (idMat N) r
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | N + 1, 0, _, ⟨_, _, h⟩ => by
    have h00 := h 0 0
    simp only [idMat, ↓reduceIte, finSum] at h00
    exact Field.zero_ne_one h00.symm
  | N + 1, r + 1, hlt, ⟨U, V, h⟩ => by
    -- Find a coordinate `k₀` with `U 0 k₀ ≠ 0` (must exist since `idMat (N+1) 0 0 = 1 ≠ 0`)
    have hex : ∃ k₀ : Fin (r + 1), U 0 k₀ ≠ 𝟘 := by
      apply Classical.byContradiction
      intro hno
      have hall0 : ∀ k : Fin (r + 1), U 0 k ⊠ V 0 k = 𝟘 := by
        intro k
        have huk : U 0 k = 𝟘 := by
          apply Classical.byContradiction; intro hne; exact hno ⟨k, hne⟩
        rw [huk, zero_mul]
      have h00 := h 0 0
      rw [finSum_congr hall0, finSum_zero] at h00
      simp only [idMat, ↓reduceIte] at h00
      exact Field.zero_ne_one h00.symm
    rcases hex with ⟨k₀, hk₀⟩
    -- Schur-complement elimination of row `0` and column `k₀`
    let invU := Field.inv (U 0 k₀)
    let U' : Fin N → Fin r → F := fun i k =>
      U i.succ (skipIdx k₀ k) ⊞ ⊖((U i.succ k₀ ⊠ invU) ⊠ U 0 (skipIdx k₀ k))
    let V' : Fin N → Fin r → F := fun j k => V j.succ (skipIdx k₀ k)
    apply identity_not_rank_lt N r (by omega)
    refine ⟨U', V', fun i j => ?_⟩
    -- Note `∑_k U 0 k * V j.succ k = idMat (N + 1) 0 j.succ = 0`
    have hrow0 : finSum (fun k : Fin (r + 1) => U 0 k ⊠ V j.succ k) = 𝟘 := by
      have h0j := h 0 j.succ
      simp only [idMat, (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
      exact h0j.symm
    have hrow0_split := finSum_skip k₀ (fun k : Fin (r + 1) => U 0 k ⊠ V j.succ k)
    rw [hrow0] at hrow0_split
    -- Compute `∑_{k : Fin r} U' i k * V' j k`
    have hU'V' : finSum (fun k : Fin r => U' i k ⊠ V' j k) =
        finSum (fun k : Fin r => U i.succ (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k)) ⊞
        ⊖((U i.succ k₀ ⊠ invU) ⊠
          finSum (fun k : Fin r => U 0 (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k))) := by
      have h1 : ∀ k : Fin r, U' i k ⊠ V' j k =
          (U i.succ (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k)) ⊞
          (⊖(U i.succ k₀ ⊠ invU) ⊠ (U 0 (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k))) := by
        intro k
        simp only [U', V']
        rw [right_distrib, neg_mul, neg_mul]
        congr 1; congr 1; ac_rfl
      rw [finSum_congr h1, finSum_add, finSum_mul_left, neg_mul]
    -- From `hrow0_split`: `U 0 k₀ * V j.succ k₀ + rest0 = 0`, so `-(c * rest0) = c * (U 0 k₀ * V j.succ k₀)`
    have hcancel_term :
        ⊖((U i.succ k₀ ⊠ invU) ⊠
          finSum (fun k : Fin r => U 0 (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k))) =
        U i.succ k₀ ⊠ V j.succ k₀ := by
      have hsum0 :
          (U i.succ k₀ ⊠ invU) ⊠ (U 0 k₀ ⊠ V j.succ k₀) ⊞
          (U i.succ k₀ ⊠ invU) ⊠
            finSum (fun k : Fin r => U 0 (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k)) = 𝟘 := by
        rw [← Field.left_distrib, ← hrow0_split, mul_zero]
      have hfirst : (U i.succ k₀ ⊠ invU) ⊠ (U 0 k₀ ⊠ V j.succ k₀) = U i.succ k₀ ⊠ V j.succ k₀ := by
        calc (U i.succ k₀ ⊠ invU) ⊠ (U 0 k₀ ⊠ V j.succ k₀)
            = (U 0 k₀ ⊠ invU) ⊠ (U i.succ k₀ ⊠ V j.succ k₀) := by ac_rfl
          _ = 𝟙 ⊠ (U i.succ k₀ ⊠ V j.succ k₀) := by rw [Field.mul_inv_cancel _ hk₀]
          _ = U i.succ k₀ ⊠ V j.succ k₀ := Field.one_mul _
      rw [hfirst] at hsum0
      apply add_left_cancel (a := (U i.succ k₀ ⊠ invU) ⊠
        finSum (fun k : Fin r => U 0 (skipIdx k₀ k) ⊠ V j.succ (skipIdx k₀ k)))
      rw [add_right_neg, Field.add_comm, hsum0]
    rw [hU'V', hcancel_term, Field.add_comm, ← finSum_skip k₀ (fun k => U i.succ k ⊠ V j.succ k)]
    have hij := h i.succ j.succ
    rw [← hij]
    simp only [idMat]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : i.succ ≠ j.succ := fun h' => heq (Fin.succ_inj.mp h')
      simp [heq, hne]

end FieldTheory

/-- Concrete instance: the binary field `F₂ = Bool`. -/
instance : Field Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel := by intro a ha; cases a <;> simp_all
  zero_ne_one := by decide

/-- **Corollary (Equality Lower Bound via Log-Rank over `F₂`)**:
    Every deterministic protocol computing `EQ_n` on `Fin (2 ^ n)` has depth `≥ n`. -/
theorem eq_log_rank_lower_bound {n : Nat}
    (P : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)))
    (hcomp : ∀ x y, P.eval x y = decide (x = y)) :
    n ≤ P.depth := by
  have hmat : commMat (F := Bool) (fun x y : Fin (2 ^ n) => decide (x = y)) =
      idMat (F := Bool) (2 ^ n) := by
    funext x y; by_cases h : x = y <;> simp [commMat, idMat, h]
  have hbound : 2 ^ n ≤ 2 ^ P.depth := by
    apply log_rank_lower_bound (F := Bool) (f := fun x y => decide (x = y)) (R := 2 ^ n)
    · intro r hr
      rw [hmat]
      exact identity_not_rank_lt (F := Bool) (2 ^ n) r hr
    · exact hcomp
  apply Classical.byContradiction
  intro hlt
  have hgt : P.depth < n := by omega
  have hpow : 2 ^ P.depth < 2 ^ n := Nat.pow_lt_pow_right (by omega) hgt
  omega

#print axioms protocol_hasRankLe_oneLeaves
#print axioms log_rank_lower_bound
#print axioms identity_not_rank_lt
#print axioms eq_log_rank_lower_bound

end ComplexityTheory.CommunicationLogRank
