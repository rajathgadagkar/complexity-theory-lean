/-!
# Random Self-Reducibility of the Permanent (Lipton's Theorem, 1991)

Zero-dependency Lean 4 formalization of Richard Lipton's (1991) worst-case to
average-case reduction for the permanent over any finite field `F` of size
`|F| ≥ n + 2`:

  Given any oracle `O : Matrix F n → F` that agrees with `perm` on all but
  `errCount` matrices out of `|F|^(n²)`, and any `n + 1` distinct nonzero
  field elements `ts = [t₁, ..., t_{n+1}]`, Lipton's randomized evaluator
    `liptonEval O ts A R := interpZero ts (fun t => O (A + t · R))`
  recovers `perm A` on *every* worst-case matrix `A` for all but at most
  `(n + 1) · errCount` choices of the random mask `R`:

    `|{R : liptonEval O ts A R ≠ perm A}| ≤ (n + 1) · |{M : O M ≠ perm M}|`.

In particular, an oracle with average-case error `< 1 / (3 (n + 1))` yields a
worst-case randomized algorithm computing `perm A` with probability `> 2 / 3`
for every `n × n` matrix `A`.

Core verified components:
1. **Univariate Polynomial Algebra & Root Bound (`poly_eval_zero_of_many_roots`)**:
   Constructive Ruffini synthetic division over `FinField F` proves that any
   polynomial of degree `≤ n` vanishing on `n + 1` distinct points vanishes everywhere.
2. **Lagrange Interpolation at `0` (`lagrange_interp_zero`)**:
   Exact recovery of `P(0)` from `P(t₁), ..., P(t_{n+1})` for every polynomial
   `P` of degree `≤ n`.
3. **Permanent Along a Matrix Line (`perm_line_poly`)**:
   For any `A, R : Matrix F n`, `t ↦ perm (A + t · R)` is a univariate
   polynomial of degree `≤ n` whose value at `0` is `perm A`.
4. **Affine Masking Bijection & Union Bound (`lipton_random_self_reducibility`)**:
   For each `t ≠ 0`, `R ↦ A + t · R` is a bijection on `Matrix F n`, yielding
   the exact worst-case to average-case error bound.
-/

namespace ComplexityTheory.PermanentRSR

/-! ## 1. Finite Field Abstraction -/

/-- A finite field `F` with explicit algebraic laws and complete `Nodup` enumeration. -/
class FinField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  decEq : DecidableEq F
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
  elems : List F
  elems_nodup : elems.Nodup
  mem_elems : ∀ a : F, a ∈ elems

section FieldProps

variable {F : Type} [FinField F]

instance : Std.Associative (FinField.add (F := F)) := ⟨FinField.add_assoc⟩
instance : Std.Commutative (FinField.add (F := F)) := ⟨FinField.add_comm⟩
instance : Std.Associative (FinField.mul (F := F)) := ⟨FinField.mul_assoc⟩
instance : Std.Commutative (FinField.mul (F := F)) := ⟨FinField.mul_comm⟩

local notation "𝟘" => (FinField.zero : F)
local notation "𝟙" => (FinField.one : F)
local infixl:65 " ⊞ " => FinField.add
local infixl:70 " ⊠ " => FinField.mul
local prefix:75 "⊖" => FinField.neg
local infixl:65 " ⊟ " => fun a b => FinField.add a (FinField.neg b)

private theorem add_zero (a : F) : a ⊞ 𝟘 = a := by
  rw [FinField.add_comm, FinField.zero_add]

private theorem add_right_neg (a : F) : a ⊞ ⊖a = 𝟘 := by
  rw [FinField.add_comm, FinField.add_left_neg]

private theorem mul_one (a : F) : a ⊠ 𝟙 = a := by
  rw [FinField.mul_comm, FinField.one_mul]

private theorem right_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [FinField.mul_comm, FinField.left_distrib, FinField.mul_comm c a, FinField.mul_comm c b]

private theorem add_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have := congrArg (fun x => (⊖a) ⊞ x) h
  rw [← FinField.add_assoc, FinField.add_left_neg, FinField.zero_add,
      ← FinField.add_assoc, FinField.add_left_neg, FinField.zero_add] at this
  exact this

private theorem mul_zero (a : F) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← FinField.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

private theorem zero_mul (a : F) : 𝟘 ⊠ a = 𝟘 := by
  rw [FinField.mul_comm, mul_zero]

private theorem mul_neg (a b : F) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  apply add_left_cancel (a := a ⊠ b)
  rw [← FinField.left_distrib, add_right_neg, mul_zero, add_right_neg]

private theorem neg_mul (a b : F) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [FinField.mul_comm, mul_neg, FinField.mul_comm]

private theorem sub_self (a : F) : a ⊟ a = 𝟘 := add_right_neg a

private theorem sub_eq_zero_iff (a b : F) : a ⊟ b = 𝟘 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (fun x => x ⊞ b) h
    rw [FinField.add_assoc, FinField.add_left_neg, add_zero, FinField.zero_add] at this
    exact this
  · rintro rfl; exact sub_self a

private theorem inv_mul_cancel {a : F} (h : a ≠ 𝟘) : FinField.inv a ⊠ a = 𝟙 := by
  rw [FinField.mul_comm]; exact FinField.mul_inv_cancel a h

private theorem mul_eq_zero_iff {a b : F} : a ⊠ b = 𝟘 ↔ a = 𝟘 ∨ b = 𝟘 := by
  constructor
  · intro h
    letI := FinField.decEq (F := F)
    by_cases ha : a = 𝟘
    · exact Or.inl ha
    · right
      have := congrArg (fun x => FinField.inv a ⊠ x) h
      rw [← FinField.mul_assoc, inv_mul_cancel ha, FinField.one_mul, mul_zero] at this
      exact this
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

/-- Field sum over a list. -/
def fSum {α : Type} (l : List α) (g : α → F) : F :=
  l.foldr (fun a acc => g a ⊞ acc) 𝟘

theorem fSum_nil {α : Type} (g : α → F) : fSum [] g = 𝟘 := rfl

theorem fSum_cons {α : Type} (a : α) (rest : List α) (g : α → F) :
    fSum (a :: rest) g = g a ⊞ fSum rest g := rfl

theorem fSum_congr {α : Type} {l : List α} {g h : α → F}
    (hgh : ∀ a ∈ l, g a = h a) : fSum l g = fSum l h := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [fSum_cons, fSum_cons, hgh a (List.mem_cons_self ..),
      ih (fun x hx => hgh x (List.mem_cons_of_mem a hx))]

theorem fSum_eq_single {α : Type} {l : List α} (hNodup : l.Nodup)
    {a₀ : α} (ha₀ : a₀ ∈ l) {g : α → F} (hzero : ∀ a ∈ l, a ≠ a₀ → g a = 𝟘) :
    fSum l g = g a₀ := by
  induction l with
  | nil => cases ha₀
  | cons a rest ih =>
    rw [List.nodup_cons] at hNodup
    rw [fSum_cons]
    classical
    by_cases h : a = a₀
    · subst h
      have hrest : fSum rest g = 𝟘 := by
        have h0 : ∀ x ∈ rest, g x = 𝟘 :=
          fun x hx => hzero x (List.mem_cons_of_mem a hx) (fun heq => hNodup.1 (heq ▸ hx))
        clear ih hzero ha₀ hNodup
        induction rest with
        | nil => rfl
        | cons y t iht =>
          rw [fSum_cons, h0 y (List.mem_cons_self ..),
            iht (fun z hz => h0 z (List.mem_cons_of_mem y hz)), FinField.zero_add]
      rw [hrest, add_zero]
    · rw [hzero a (List.mem_cons_self ..) h, FinField.zero_add]
      have ha₀' : a₀ ∈ rest := by
        rcases List.mem_cons.mp ha₀ with rfl | hmem
        · exact absurd rfl h
        · exact hmem
      exact ih hNodup.2 ha₀' (fun x hx hne => hzero x (List.mem_cons_of_mem a hx) hne)

/-! ## 2. Univariate Polynomials, Root Bound, and Lagrange Interpolation -/

/-- Univariate polynomial over `F` as a list of coefficients `[c₀, c₁, ..., c_d]`. -/
abbrev Poly (F : Type) := List F

/-- Horner evaluation of a polynomial at `t ∈ F`. -/
def polyEval : Poly F → F → F
  | [], _ => 𝟘
  | c :: rest, t => c ⊞ (t ⊠ polyEval rest t)

/-- Pointwise addition of polynomials (preserving max length). -/
def polyAdd : Poly F → Poly F → Poly F
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a ⊞ b) :: polyAdd p q

theorem polyAdd_length_le : ∀ (p q : Poly F),
    (polyAdd p q).length ≤ max p.length q.length
  | [], q => by simp [polyAdd]
  | a :: p, [] => by simp [polyAdd]
  | a :: p, b :: q => by
    simp only [polyAdd, List.length_cons]
    have ih := polyAdd_length_le p q
    omega

theorem polyEval_add : ∀ (p q : Poly F) (t : F),
    polyEval (polyAdd p q) t = polyEval p t ⊞ polyEval q t
  | [], q, t => by simp [polyAdd, polyEval, FinField.zero_add]
  | a :: p, [], t => by simp [polyAdd, polyEval, add_zero]
  | a :: p, b :: q, t => by
    simp only [polyAdd, polyEval, polyEval_add p q t, FinField.left_distrib]
    ac_rfl

/-- Negation of a polynomial. -/
def polyNeg (p : Poly F) : Poly F := p.map FinField.neg

theorem polyNeg_length (p : Poly F) : (polyNeg p).length = p.length := List.length_map ..

theorem polyEval_neg (p : Poly F) (t : F) :
    polyEval (polyNeg p) t = ⊖(polyEval p t) := by
  induction p with
  | nil =>
    simp only [polyNeg, List.map_nil, polyEval]
    apply add_left_cancel (a := 𝟘)
    rw [FinField.zero_add, add_right_neg]
  | cons a rest ih =>
    simp only [polyNeg, List.map_cons, polyEval] at ih ⊢
    rw [ih, mul_neg]
    apply add_left_cancel (a := a ⊞ (t ⊠ polyEval rest t))
    rw [add_right_neg]
    calc (a ⊞ (t ⊠ polyEval rest t)) ⊞ ((⊖a) ⊞ ⊖(t ⊠ polyEval rest t))
        = (a ⊞ ⊖a) ⊞ ((t ⊠ polyEval rest t) ⊞ ⊖(t ⊠ polyEval rest t)) := by ac_rfl
      _ = 𝟘 := by rw [add_right_neg, add_right_neg, add_zero]

/-- Scalar multiplication of a polynomial. -/
def polyScale (c : F) (p : Poly F) : Poly F := p.map (fun a => c ⊠ a)

theorem polyScale_length (c : F) (p : Poly F) : (polyScale c p).length = p.length :=
  List.length_map ..

theorem polyEval_scale (c : F) (p : Poly F) (t : F) :
    polyEval (polyScale c p) t = c ⊠ polyEval p t := by
  induction p with
  | nil => simp [polyScale, polyEval, mul_zero]
  | cons a rest ih =>
    simp only [polyScale, List.map_cons, polyEval] at ih ⊢
    rw [ih, FinField.left_distrib]
    congr 1; ac_rfl

/-- Multiplication of a polynomial by a linear factor `(c₀ + c₁ · x)`. -/
def polyMulLinear (c₀ c₁ : F) (p : Poly F) : Poly F :=
  polyAdd (polyScale c₀ p) (𝟘 :: polyScale c₁ p)

theorem polyMulLinear_length_le (c₀ c₁ : F) (p : Poly F) :
    (polyMulLinear c₀ c₁ p).length ≤ p.length + 1 := by
  have h := polyAdd_length_le (polyScale c₀ p) (𝟘 :: polyScale c₁ p)
  simp only [polyScale_length, List.length_cons] at h
  dsimp only [polyMulLinear]
  omega

theorem polyEval_mulLinear (c₀ c₁ : F) (p : Poly F) (t : F) :
    polyEval (polyMulLinear c₀ c₁ p) t = (c₀ ⊞ (t ⊠ c₁)) ⊠ polyEval p t := by
  rw [polyMulLinear, polyEval_add, polyEval_scale, polyEval, FinField.zero_add,
      polyEval_scale, right_distrib]
  congr 1; ac_rfl

/-- Ruffini synthetic division: divides `p` by `(x - r)`, returning `(quotient, remainder)`. -/
def ruffini (r : F) : Poly F → Poly F × F
  | [] => ([], 𝟘)
  | [c] => ([], c)
  | c :: d :: rest =>
    let (q, rem) := ruffini r (d :: rest)
    (rem :: q, c ⊞ (r ⊠ rem))

private theorem ruffini_length_le : ∀ (r : F) (p : Poly F),
    (ruffini r p).1.length + 1 ≤ p.length ∨ p = []
  | _, [] => Or.inr rfl
  | _, [_] => Or.inl (by simp [ruffini])
  | r, _ :: d :: rest => by
    left
    have ih := ruffini_length_le r (d :: rest)
    rcases ih with h | h
    · simp only [ruffini, List.length_cons] at h ⊢; omega
    · cases h

private theorem ruffini_rem_eq_eval : ∀ (r : F) (p : Poly F),
    (ruffini r p).2 = polyEval p r
  | _, [] => rfl
  | _, [c] => by simp [ruffini, polyEval, mul_zero, add_zero]
  | r, c :: d :: rest => by
    simp only [ruffini, polyEval, ruffini_rem_eq_eval r (d :: rest)]

private theorem ruffini_quot_eval : ∀ (r : F) (p : Poly F) (t : F),
    polyEval p t = ((t ⊟ r) ⊠ polyEval (ruffini r p).1 t) ⊞ (ruffini r p).2
  | _, [], t => by simp [ruffini, polyEval, mul_zero, add_zero]
  | _, [c], t => by simp [ruffini, polyEval, mul_zero, FinField.zero_add, add_zero]
  | r, c :: d :: rest, t => by
    have ih := ruffini_quot_eval r (d :: rest) t
    simp only [ruffini, polyEval] at ih ⊢
    rw [ih]
    generalize polyEval (ruffini r (d :: rest)).1 t = q
    generalize (ruffini r (d :: rest)).2 = rem
    rw [FinField.left_distrib t, FinField.left_distrib (t ⊞ ⊖r)]
    have hmul : t ⊠ ((t ⊞ ⊖r) ⊠ q) = (t ⊞ ⊖r) ⊠ (t ⊠ q) := by ac_rfl
    have hsub : (t ⊞ ⊖r) ⊠ rem = (t ⊠ rem) ⊞ ⊖(r ⊠ rem) := by rw [right_distrib, neg_mul]
    rw [hmul, hsub]
    calc c ⊞ (((t ⊞ ⊖r) ⊠ (t ⊠ q)) ⊞ (t ⊠ rem))
        = c ⊞ (((t ⊞ ⊖r) ⊠ (t ⊠ q)) ⊞ ((t ⊠ rem) ⊞ ((r ⊠ rem) ⊞ ⊖(r ⊠ rem)))) := by
          rw [add_right_neg, add_zero]
      _ = (((t ⊠ rem) ⊞ ⊖(r ⊠ rem)) ⊞ ((t ⊞ ⊖r) ⊠ (t ⊠ q))) ⊞ (c ⊞ (r ⊠ rem)) := by
          ac_rfl

/-- **Univariate Root Bound over a Field**:
    If `p` has length `≤ k` (degree `< k`) and vanishes at `k` distinct points in `rs`,
    then `polyEval p t = 0` for *every* `t ∈ F`. -/
theorem poly_eval_zero_of_many_roots :
    ∀ (k : Nat) (p : Poly F) (rs : List F),
      p.length ≤ k → rs.Nodup → rs.length = k →
      (∀ r ∈ rs, polyEval p r = 𝟘) →
      ∀ t : F, polyEval p t = 𝟘
  | 0, p, _, hlen, _, _, _, t => by
    cases p with
    | nil => rfl
    | cons _ _ => simp at hlen
  | k + 1, p, rs, hlen, hNodup, hrlen, hroots, t => by
    cases rs with
    | nil => simp at hrlen
    | cons r rest =>
      cases p with
      | nil => rfl
      | cons c ps =>
        rw [List.nodup_cons] at hNodup
        have hr0 : polyEval (c :: ps) r = 𝟘 := hroots r (List.mem_cons_self ..)
        have hdiv := ruffini_quot_eval r (c :: ps)
        have hrem : (ruffini r (c :: ps)).2 = 𝟘 := by rw [ruffini_rem_eq_eval, hr0]
        have hqlen : (ruffini r (c :: ps)).1.length ≤ k := by
          rcases ruffini_length_le r (c :: ps) with h | h
          · omega
          · cases h
        have hqroots : ∀ r' ∈ rest, polyEval (ruffini r (c :: ps)).1 r' = 𝟘 := by
          intro r' hr'
          have h1 := hdiv r'
          rw [hrem, add_zero, hroots r' (List.mem_cons_of_mem r hr')] at h1
          rcases mul_eq_zero_iff.mp h1.symm with hdiff | hq0
          · have heq : r' = r := (sub_eq_zero_iff r' r).mp hdiff
            exact absurd (heq ▸ hr') hNodup.1
          · exact hq0
        have hqzero := poly_eval_zero_of_many_roots k (ruffini r (c :: ps)).1 rest
          hqlen hNodup.2 (by simp at hrlen; omega) hqroots t
        rw [hdiv t, hqzero, hrem, mul_zero, add_zero]

/-- Lagrange basis polynomial `L_{r, others}(x) = ∏_{s ∈ others} (x - s) / (r - s)`. -/
def lagrangeBasis (r : F) : List F → Poly F
  | [] => [𝟙]
  | s :: rest =>
    let invDiff := FinField.inv (r ⊟ s)
    polyMulLinear ((⊖s) ⊠ invDiff) invDiff (lagrangeBasis r rest)

theorem lagrangeBasis_length_le (r : F) : ∀ (others : List F),
    (lagrangeBasis r others).length ≤ others.length + 1
  | [] => Nat.le_refl 1
  | s :: rest => by
    simp only [lagrangeBasis, List.length_cons]
    have h1 := polyMulLinear_length_le ((⊖s) ⊠ FinField.inv (r ⊞ ⊖s)) (FinField.inv (r ⊞ ⊖s))
      (lagrangeBasis r rest)
    have ih := lagrangeBasis_length_le r rest
    omega

theorem lagrangeBasis_eval_self (r : F) : ∀ (others : List F),
    r ∉ others → polyEval (lagrangeBasis r others) r = 𝟙
  | [], _ => by simp [lagrangeBasis, polyEval, mul_zero, add_zero]
  | s :: rest, hnot => by
    have hne : r ≠ s := fun heq => hnot (heq ▸ List.mem_cons_self ..)
    have hnot' : r ∉ rest := fun hmem => hnot (List.mem_cons_of_mem s hmem)
    have hdiff_ne : r ⊟ s ≠ 𝟘 := fun h => hne ((sub_eq_zero_iff r s).mp h)
    simp only [lagrangeBasis, polyEval_mulLinear, lagrangeBasis_eval_self r rest hnot', mul_one]
    have hfactor : ((⊖s) ⊠ FinField.inv (r ⊟ s)) ⊞ (r ⊠ FinField.inv (r ⊟ s)) =
        (r ⊟ s) ⊠ FinField.inv (r ⊟ s) := by
      rw [← right_distrib, FinField.add_comm (⊖s) r]
    rw [hfactor, FinField.mul_inv_cancel _ hdiff_ne]

theorem lagrangeBasis_eval_other (r : F) : ∀ (others : List F) {u : F},
    u ∈ others → polyEval (lagrangeBasis r others) u = 𝟘
  | [], _, hu => by cases hu
  | s :: rest, u, hu => by
    simp only [lagrangeBasis, polyEval_mulLinear]
    rcases List.mem_cons.mp hu with rfl | hu'
    · have h0 : ((⊖u) ⊠ FinField.inv (r ⊟ u)) ⊞ (u ⊠ FinField.inv (r ⊟ u)) = 𝟘 := by
        rw [← right_distrib, FinField.add_left_neg, zero_mul]
      rw [h0, zero_mul]
    · rw [lagrangeBasis_eval_other r rest hu', mul_zero]

/-- Lagrange interpolation polynomial `Q(x) = ∑_{r ∈ ts} vals(r) · L_r(x)`. -/
def lagrangePoly (ts : List F) (vals : F → F) : Poly F :=
  letI := FinField.decEq (F := F)
  ts.foldr (fun r acc =>
    polyAdd (polyScale (vals r) (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r))))) acc) []

private theorem lagrangePoly_length_le_aux (ts : List F) (vals : F → F) :
    ∀ (L : List F), (∀ r ∈ L, r ∈ ts) →
      letI := FinField.decEq (F := F)
      (L.foldr (fun r acc =>
        polyAdd (polyScale (vals r) (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r))))) acc) []).length ≤
      ts.length := by
  letI := FinField.decEq (F := F)
  intro L hL
  let step : F → Poly F → Poly F := fun r acc =>
    polyAdd (polyScale (vals r) (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r))))) acc
  change (L.foldr step []).length ≤ ts.length
  induction L with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldr_cons]
    have h1 := polyAdd_length_le
      (polyScale (vals r) (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r)))))
      (rest.foldr step [])
    have hr_in : r ∈ ts := hL r (List.mem_cons_self ..)
    have hfilt_lt : (ts.filter (fun s => decide (s ≠ r))).length < ts.length := by
      clear h1 ih hL
      induction ts with
      | nil => cases hr_in
      | cons a t iht =>
        simp only [List.filter_cons, List.length_cons]
        by_cases har : a = r
        · subst har
          have hdec : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hle : (t.filter (fun s => decide (s ≠ a))).length ≤ t.length :=
            List.length_filter_le _ _
          omega
        · have hdec : decide (a ≠ r) = true := decide_eq_true har
          rw [hdec]
          simp only [↓reduceIte, List.length_cons]
          rcases List.mem_cons.mp hr_in with rfl | hr'
          · exact absurd rfl har
          · have := iht hr'; omega
    have hb := lagrangeBasis_length_le r (ts.filter (fun s => decide (s ≠ r)))
    have hih := ih (fun x hx => hL x (List.mem_cons_of_mem r hx))
    rw [polyScale_length] at h1
    dsimp only [step] at h1 hih ⊢
    omega

private theorem lagrangePoly_eval_eq_fSum (ts : List F) (vals : F → F) (x : F) :
    letI := FinField.decEq (F := F)
    polyEval (lagrangePoly ts vals) x =
    fSum ts (fun r => vals r ⊠ polyEval (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r)))) x) := by
  letI := FinField.decEq (F := F)
  simp only [lagrangePoly]
  have hgen : ∀ (L : List F),
      polyEval (L.foldr (fun r acc =>
        polyAdd (polyScale (vals r) (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r))))) acc) []) x =
      fSum L (fun r => vals r ⊠ polyEval (lagrangeBasis r (ts.filter (fun s => decide (s ≠ r)))) x) := by
    intro L
    induction L with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.foldr_cons, fSum_cons, polyEval_add, polyEval_scale, ih]
  exact hgen ts

/-- Evaluation of the Lagrange interpolant at `0`. -/
def interpZero (ts : List F) (vals : F → F) : F :=
  polyEval (lagrangePoly ts vals) 𝟘

theorem interpZero_congr (ts : List F) {v₁ v₂ : F → F}
    (h : ∀ t ∈ ts, v₁ t = v₂ t) :
    interpZero ts v₁ = interpZero ts v₂ := by
  letI := FinField.decEq (F := F)
  simp only [interpZero, lagrangePoly_eval_eq_fSum]
  apply fSum_congr
  intro r hr
  rw [h r hr]

/-- **Lagrange Interpolation at `0`**:
    For any `Nodup` list `ts` of length `n + 1` and any polynomial `P` of length `≤ n + 1`
    (degree `≤ n`), `interpZero ts (polyEval P) = polyEval P 0`. -/
theorem lagrange_interp_zero {n : Nat} (ts : List F) (hNodup : ts.Nodup)
    (hlen : ts.length = n + 1) (P : Poly F) (hP : P.length ≤ n + 1) :
    interpZero ts (polyEval P) = polyEval P 𝟘 := by
  letI := FinField.decEq (F := F)
  let Q := lagrangePoly ts (polyEval P)
  have hQlen : Q.length ≤ n + 1 := by
    have haux := lagrangePoly_length_le_aux ts (polyEval P) ts (fun _ h => h)
    dsimp only [Q, lagrangePoly]
    omega
  have hQagree : ∀ r ∈ ts, polyEval Q r = polyEval P r := by
    intro r hr
    rw [lagrangePoly_eval_eq_fSum]
    rw [fSum_eq_single hNodup hr]
    · have hnot : r ∉ ts.filter (fun s => decide (s ≠ r)) := by
        intro hmem
        have := (List.mem_filter.mp hmem).2
        simp at this
      rw [lagrangeBasis_eval_self r _ hnot, mul_one]
    · intro s hs hne
      have hmem : r ∈ ts.filter (fun u => decide (u ≠ s)) := by
        rw [List.mem_filter]
        exact ⟨hr, by simp [Ne.symm hne]⟩
      rw [lagrangeBasis_eval_other s _ hmem, mul_zero]
  -- `D = P - Q` has length `≤ n + 1` and vanishes at all `n + 1` points of `ts`
  let D := polyAdd P (polyNeg Q)
  have hDlen : D.length ≤ n + 1 := by
    have hadd := polyAdd_length_le P (polyNeg Q)
    rw [polyNeg_length] at hadd
    dsimp only [D]
    omega
  have hDroots : ∀ r ∈ ts, polyEval D r = 𝟘 := by
    intro r hr
    simp only [D, polyEval_add, polyEval_neg, hQagree r hr, add_right_neg]
  have hD0 := poly_eval_zero_of_many_roots (n + 1) D ts hDlen hNodup hlen hDroots 𝟘
  simp only [D, polyEval_add, polyEval_neg] at hD0
  exact ((sub_eq_zero_iff (polyEval P 𝟘) (polyEval Q 𝟘)).mp hD0).symm

/-! ## 3. Matrix Permanent and Degree-`n` Line Polynomial -/

/-- An `n × n` matrix over `F`. -/
abbrev Matrix (F : Type) (n : Nat) := Fin n → Fin n → F

/-- Delete row `0` and column `j` from an `(n + 1) × (n + 1)` matrix. -/
def minor {n : Nat} (A : Matrix F (n + 1)) (j : Fin (n + 1)) : Matrix F n :=
  fun r c => A r.succ (if c.val < j.val then c.castSucc else c.succ)

/-- The permanent of an `n × n` matrix over `F`, via Laplace expansion along row `0`. -/
def perm : {n : Nat} → Matrix F n → F
  | 0, _ => 𝟙
  | n + 1, A =>
    fSum (List.finRange (n + 1)) (fun j => A 0 j ⊠ perm (minor A j))

/-- Matrix line `L_{A, R}(t) = A + t · R`. -/
def matLine {n : Nat} (A R : Matrix F n) (t : F) : Matrix F n :=
  fun i j => A i j ⊞ (t ⊠ R i j)

theorem matLine_zero {n : Nat} (A R : Matrix F n) :
    matLine A R 𝟘 = A := by
  funext i j; simp [matLine, zero_mul, add_zero]

private theorem minor_matLine {n : Nat} (A R : Matrix F (n + 1)) (j : Fin (n + 1)) (t : F) :
    minor (matLine A R t) j = matLine (minor A j) (minor R j) t := by
  funext r c; rfl

/-- **Degree-`n` Polynomial Lemma for the Permanent**:
    For any `n × n` matrices `A, R` over `F`, there exists a univariate polynomial
    `P` of length `≤ n + 1` (degree `≤ n`) such that `polyEval P t = perm (A + t · R)`
    for all `t ∈ F`. -/
theorem perm_line_poly : ∀ {n : Nat} (A R : Matrix F n),
    ∃ P : Poly F, P.length ≤ n + 1 ∧ ∀ t : F, polyEval P t = perm (matLine A R t)
  | 0, _, _ => ⟨[𝟙], Nat.le_refl 1, fun t => by simp [polyEval, perm, mul_zero, add_zero]⟩
  | n + 1, A, R => by
    -- Build the sum of `(A 0 j + t * R 0 j) * P_j(t)` over `j ∈ List.finRange (n + 1)`
    have hcol : ∀ j : Fin (n + 1),
        ∃ Pj : Poly F, Pj.length ≤ n + 2 ∧
          ∀ t : F, polyEval Pj t = (A 0 j ⊞ (t ⊠ R 0 j)) ⊠ perm (minor (matLine A R t) j) := by
      intro j
      rcases perm_line_poly (minor A j) (minor R j) with ⟨Q, hQlen, hQeval⟩
      refine ⟨polyMulLinear (A 0 j) (R 0 j) Q, ?_, fun t => ?_⟩
      · have := polyMulLinear_length_le (A 0 j) (R 0 j) Q; omega
      · rw [polyEval_mulLinear, hQeval t, minor_matLine]
    classical
    let colPoly : Fin (n + 1) → Poly F := fun j => Classical.choose (hcol j)
    let P : Poly F := (List.finRange (n + 1)).foldr (fun j acc => polyAdd (colPoly j) acc) []
    have hfold : ∀ (L : List (Fin (n + 1))),
        (L.foldr (fun j acc => polyAdd (colPoly j) acc) []).length ≤ n + 2 ∧
        ∀ t : F, polyEval (L.foldr (fun j acc => polyAdd (colPoly j) acc) []) t =
          fSum L (fun j => (A 0 j ⊞ (t ⊠ R 0 j)) ⊠ perm (minor (matLine A R t) j)) := by
      intro L
      induction L with
      | nil => exact ⟨Nat.zero_le _, fun _ => rfl⟩
      | cons j rest ih =>
        have hspec := Classical.choose_spec (hcol j)
        constructor
        · simp only [List.foldr_cons]
          have h1 := polyAdd_length_le (colPoly j) (rest.foldr (fun j acc => polyAdd (colPoly j) acc) [])
          have h2 : (colPoly j).length ≤ n + 2 := hspec.1
          have h3 := ih.1
          omega
        · intro t
          simp only [List.foldr_cons, fSum_cons, polyEval_add, ih.2 t]
          rw [hspec.2 t]
    exact ⟨P, (hfold _).1, (hfold _).2⟩

/-! ## 4. Complete Matrix Enumeration, Affine Bijection & Lipton's Theorem -/

private def consFin {α : Type} {k : Nat} (a : α) (f : Fin k → α) : Fin (k + 1) → α :=
  Fin.cases a f

private theorem consFin_inj {α : Type} {k : Nat} {a₁ a₂ : α} {f₁ f₂ : Fin k → α}
    (h : consFin a₁ f₁ = consFin a₂ f₂) : a₁ = a₂ ∧ f₁ = f₂ := by
  constructor
  · exact congrFun h 0
  · funext i; exact congrFun h i.succ

private def allFinFuns {α : Type} (dom : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 => dom.flatMap (fun a => (allFinFuns dom k).map (consFin a))

private theorem mem_allFinFuns {α : Type} {dom : List α} (hdom : ∀ a : α, a ∈ dom) :
    ∀ {k : Nat} (f : Fin k → α), f ∈ allFinFuns dom k
  | 0, f => by
    simp only [allFinFuns, List.mem_singleton]; funext i; exact Fin.elim0 i
  | k + 1, f => by
    have hf : f = consFin (f 0) (fun i => f i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hf]
    simp only [allFinFuns, List.mem_flatMap, List.mem_map]
    exact ⟨f 0, hdom _, fun i => f i.succ, mem_allFinFuns hdom _, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hl.1 (hf a' a heq ▸ ha')

private theorem nodup_flatMap_consFin {α : Type} {k : Nat} {L : List α} (hL : L.Nodup)
    {S : List (Fin k → α)} (hS : S.Nodup) :
    (L.flatMap (fun a => S.map (consFin a))).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consFin_inj h).2) hS, ih hL.2, ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hy'⟩
    rcases List.mem_map.mp hy' with ⟨_, _, rfl⟩
    have hab := (consFin_inj heq).1
    exact hL.1 (hab ▸ hb)

private theorem nodup_allFinFuns {α : Type} {dom : List α} (hNodup : dom.Nodup) :
    ∀ k : Nat, (allFinFuns dom k).Nodup
  | 0 => by simp [allFinFuns]
  | k + 1 => nodup_flatMap_consFin hNodup (nodup_allFinFuns hNodup k)

/-- Complete duplicate-free enumeration of all `|F|^(n²)` matrices in `Matrix F n`. -/
def allMatrices (n : Nat) : List (Matrix F n) :=
  allFinFuns (allFinFuns (FinField.elems (F := F)) n) n

theorem mem_allMatrices {n : Nat} (M : Matrix F n) : M ∈ allMatrices (F := F) n :=
  mem_allFinFuns (fun row => mem_allFinFuns FinField.mem_elems row) M

theorem allMatrices_nodup (n : Nat) : (allMatrices (F := F) n).Nodup :=
  nodup_allFinFuns (nodup_allFinFuns FinField.elems_nodup n) n

private theorem nodup_le_length_of_inj {α β : Type}
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup)
    (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    have haB : f a ∈ B := hmem a (List.mem_cons_self ..)
    have ⟨B₁, B₂, hB⟩ := List.append_of_mem haB
    have hrest : rest.length ≤ (B₁ ++ B₂).length := by
      apply ih (B₁ ++ B₂) hA.2
      · intro a' ha'
        have hmem' : f a' ∈ B := hmem a' (List.mem_cons_of_mem a ha')
        rw [hB] at hmem'
        simp only [List.mem_append, List.mem_cons] at hmem' ⊢
        rcases hmem' with h1 | hEq | h2
        · exact Or.inl h1
        · exact absurd (hinj a' (List.mem_cons_of_mem a ha') a (List.mem_cons_self ..) hEq)
            (fun heq => hA.1 (heq ▸ ha'))
        · exact Or.inr h2
      · intro a₁ h1 a₂ h2 heq
        exact hinj a₁ (List.mem_cons_of_mem a h1) a₂ (List.mem_cons_of_mem a h2) heq
    rw [hB]
    simp only [List.length_append, List.length_cons] at hrest ⊢
    omega

/-- For any fixed `A` and nonzero `t ≠ 0`, `R ↦ A + t · R` is injective on `Matrix F n`. -/
theorem matLine_inj {n : Nat} (A : Matrix F n) {t : F} (ht : t ≠ 𝟘)
    {R₁ R₂ : Matrix F n} (h : matLine A R₁ t = matLine A R₂ t) : R₁ = R₂ := by
  funext i j
  have hij : A i j ⊞ (t ⊠ R₁ i j) = A i j ⊞ (t ⊠ R₂ i j) := congrFun (congrFun h i) j
  have hmul : t ⊠ R₁ i j = t ⊠ R₂ i j := add_left_cancel hij
  have hinv := congrArg (fun x => FinField.inv t ⊠ x) hmul
  rw [← FinField.mul_assoc, inv_mul_cancel ht, FinField.one_mul,
      ← FinField.mul_assoc, inv_mul_cancel ht, FinField.one_mul] at hinv
  exact hinv

/-- Lipton's randomized permanent evaluator on input matrix `A` with random mask `R`
    and evaluation points `ts`. -/
def liptonEval {n : Nat} (O : Matrix F n → F) (ts : List F) (A R : Matrix F n) : F :=
  interpZero ts (fun t => O (matLine A R t))

private theorem filter_length_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem filter_any_length_le {α β : Type} (X : List α) (Y : List β)
    (R : α → β → Bool) (M : Nat)
    (hM : ∀ y ∈ Y, (X.filter (fun x => R x y)).length ≤ M) :
    (X.filter (fun x => Y.any (fun y => R x y))).length ≤ Y.length * M := by
  induction Y with
  | nil => simp
  | cons y rest ih =>
    have hstep : (X.filter (fun x => (y :: rest).any (fun y' => R x y'))).length ≤
        (X.filter (fun x => R x y)).length +
        (X.filter (fun x => rest.any (fun y' => R x y'))).length := by
      simpa only [List.any_cons] using
        filter_length_or_le X (fun x => R x y) (fun x => rest.any (fun y' => R x y'))
    have h1 := hM y (List.mem_cons_self ..)
    have h2 := ih (fun y' hy' => hM y' (List.mem_cons_of_mem y hy'))
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem filter_length_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    have hih := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq := h a (List.mem_cons_self ..) hp
      simp [hq, hih]

/-- **Lipton's Theorem — Random Self-Reducibility of the Permanent (1991)**:
    Let `ts` be any `n + 1` distinct nonzero elements of `F`, and let `O : Matrix F n → F`
    be any oracle. Then for *every* worst-case matrix `A : Matrix F n`, the number of
    random masks `R` for which `liptonEval O ts A R ≠ perm A` is at most `(n + 1)` times
    the total number of matrices where `O` errs on `perm`:
      `|{R : liptonEval O ts A R ≠ perm A}| ≤ (n + 1) · |{M : O M ≠ perm M}|`. -/
theorem lipton_random_self_reducibility {n : Nat}
    (O : Matrix F n → F) (ts : List F)
    (hNodup : ts.Nodup) (hlen : ts.length = n + 1)
    (hnonzero : ∀ t ∈ ts, t ≠ 𝟘)
    (A : Matrix F n) :
    letI := FinField.decEq (F := F)
    ((allMatrices (F := F) n).filter (fun R => decide (liptonEval O ts A R ≠ perm A))).length ≤
    (n + 1) * ((allMatrices (F := F) n).filter (fun M => decide (O M ≠ perm M))).length := by
  letI := FinField.decEq (F := F)
  let errCount := ((allMatrices (F := F) n).filter (fun M => decide (O M ≠ perm M))).length
  -- Step 1: If `liptonEval O ts A R ≠ perm A`, then `O` must err on `A + t · R` for some `t ∈ ts`.
  have hmono :
      ((allMatrices (F := F) n).filter (fun R => decide (liptonEval O ts A R ≠ perm A))).length ≤
      ((allMatrices (F := F) n).filter (fun R =>
        ts.any (fun t => decide (O (matLine A R t) ≠ perm (matLine A R t))))).length := by
    apply filter_length_mono
    intro R _ hbad
    have hne : liptonEval O ts A R ≠ perm A := of_decide_eq_true hbad
    rw [List.any_eq_true]
    apply Classical.byContradiction
    intro hno
    have hall : ∀ t ∈ ts, O (matLine A R t) = perm (matLine A R t) := by
      intro t ht
      apply Classical.byContradiction
      intro hdiff
      exact hno ⟨t, ht, decide_eq_true hdiff⟩
    rcases perm_line_poly A R with ⟨P, hPlen, hPeval⟩
    have hgood : liptonEval O ts A R = perm A := by
      calc liptonEval O ts A R
          = interpZero ts (fun t => O (matLine A R t)) := rfl
        _ = interpZero ts (polyEval P) :=
            interpZero_congr ts (fun t ht => by rw [hall t ht, hPeval t])
        _ = polyEval P 𝟘 := lagrange_interp_zero ts hNodup hlen P hPlen
        _ = perm (matLine A R 𝟘) := hPeval 𝟘
        _ = perm A := by rw [matLine_zero]
    exact hne hgood
  -- Step 2: Union bound over `t ∈ ts`, using bijectivity of `R ↦ A + t · R`.
  have hunion :
      ((allMatrices (F := F) n).filter (fun R =>
        ts.any (fun t => decide (O (matLine A R t) ≠ perm (matLine A R t))))).length ≤
      ts.length * errCount := by
    apply filter_any_length_le (allMatrices (F := F) n) ts
      (fun R t => decide (O (matLine A R t) ≠ perm (matLine A R t))) errCount
    intro t ht
    apply nodup_le_length_of_inj _ _ (fun R => matLine A R t)
      ((allMatrices_nodup (F := F) n).filter _)
    · intro R hR
      rw [List.mem_filter] at hR ⊢
      exact ⟨mem_allMatrices _, hR.2⟩
    · intro R₁ _ R₂ _ heq
      exact matLine_inj A (hnonzero t ht) heq
  rw [hlen] at hunion
  exact Nat.le_trans hmono hunion

end FieldProps

#print axioms poly_eval_zero_of_many_roots
#print axioms lagrange_interp_zero
#print axioms perm_line_poly
#print axioms lipton_random_self_reducibility

end ComplexityTheory.PermanentRSR
