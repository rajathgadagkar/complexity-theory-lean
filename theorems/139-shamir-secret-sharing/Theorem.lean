/-
  Theorem 139: Shamir's (t, n)-Threshold Secret Sharing (1979)
  =============================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes Adi Shamir's (1979) information-theoretic threshold secret sharing
  scheme over an arbitrary field `F`:
    1. `lagrange_interpolates`: Given any `Nodup` list of evaluation points `xs`
       and target values `ys`, the explicit Lagrange interpolating polynomial has
       degree `< xs.length` and satisfies `evalPoly P a = ys a` for every `a ∈ xs`.
    2. `poly_zero_of_roots`: Any polynomial of length `≤ k` that vanishes on `k`
       distinct field elements vanishes identically everywhere (Ruffini factorization).
    3. `shamir_t_reconstruction`: Any `t` distinct shares of a degree-`< t` secret
       polynomial `P` uniquely reconstruct the secret `P(0)` via Lagrange interpolation.
    4. `shamir_perfect_secrecy`: Given any `t - 1` distinct nonzero share points `xs`,
       any observed share values `ys`, and ANY candidate secret `s' : R`, there exists
       a degree-`< t` polynomial `P'` consistent with both `P'(0) = s'` and `P'(a) = ys a`
       for all `a ∈ xs`, and `P'` is unique as a polynomial function (proving
       perfect information-theoretic `(t - 1)`-privacy).
-/

namespace ComplexityTheory.ShamirSecretSharing

/-- A minimal self-contained field structure over type `R`. -/
structure Field (R : Type) where
  zero : R
  one  : R
  add  : R → R → R
  neg  : R → R
  mul  : R → R → R
  inv  : R → R
  add_comm   : ∀ a b, add a b = add b a
  add_assoc  : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add   : ∀ a, add zero a = a
  add_neg    : ∀ a, add a (neg a) = zero
  mul_comm   : ∀ a b, mul a b = mul b a
  mul_assoc  : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul    : ∀ a, mul one a = a
  mul_add    : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv    : ∀ a, a ≠ zero → mul a (inv a) = one

namespace Field

variable {R : Type} (F : Field R)

def sub (a b : R) : R := F.add a (F.neg b)

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem add_mul (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

theorem neg_add (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem add_left_cancel {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.mul_add, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b)
  rw [← F.add_mul, F.add_neg, F.zero_mul, F.add_neg]

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.neg_mul, F.mul_comm]

theorem sub_self (a : R) : F.sub a a = F.zero := F.add_neg a

theorem sub_eq_zero_iff {a b : R} : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : F.add (F.sub a b) b = F.add F.zero b := congrArg (fun x => F.add x b) h
    unfold sub at h1
    rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact F.sub_self a

theorem mul_eq_zero {a b : R} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha, F.one_mul, F.mul_zero] at h1
    exact h1

theorem inv_mul {a : R} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv a ha]

end Field

/-! ### Polynomial Representation (Coefficient List, Horner Evaluation) -/

/-- Evaluate a polynomial `c₀ + c₁ x + c₂ x² + ...` via Horner's method. -/
def evalPoly {R : Type} (F : Field R) : List R → R → R
  | [], _ => F.zero
  | c :: cs, x => F.add c (F.mul x (evalPoly F cs x))

def polyAdd {R : Type} (F : Field R) : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => F.add a b :: polyAdd F ps qs

def polyNeg {R : Type} (F : Field R) : List R → List R
  | [] => []
  | a :: ps => F.neg a :: polyNeg F ps

def polyScale {R : Type} (F : Field R) (s : R) : List R → List R
  | [] => []
  | a :: ps => F.mul s a :: polyScale F s ps

/-- Multiply polynomial `p` by the linear factor `(x - r)`. -/
def polyMulLin {R : Type} (F : Field R) (r : R) (p : List R) : List R :=
  polyAdd F (F.zero :: p) (polyScale F (F.neg r) p)

theorem evalPoly_polyAdd {R : Type} (F : Field R) (p q : List R) (x : R) :
    evalPoly F (polyAdd F p q) x = F.add (evalPoly F p x) (evalPoly F q x) := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly, F.zero_add]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly, F.add_zero]
    | cons b qs =>
      simp only [polyAdd, evalPoly, ih qs, F.mul_add]
      rw [F.add_assoc, ← F.add_assoc b, F.add_comm b (F.mul x (evalPoly F ps x)),
          F.add_assoc (F.mul x (evalPoly F ps x)), ← F.add_assoc]

theorem evalPoly_polyNeg {R : Type} (F : Field R) (p : List R) (x : R) :
    evalPoly F (polyNeg F p) x = F.neg (evalPoly F p x) := by
  induction p with
  | nil =>
    simp only [polyNeg, evalPoly]
    apply F.add_left_cancel (a := F.zero)
    rw [F.zero_add, F.add_neg]
  | cons a ps ih =>
    simp only [polyNeg, evalPoly, ih, F.mul_neg]
    apply F.add_left_cancel (a := F.add a (F.mul x (evalPoly F ps x)))
    rw [F.add_neg, F.add_assoc, ← F.add_assoc (F.mul x (evalPoly F ps x)),
        F.add_comm (F.mul x (evalPoly F ps x)) (F.neg a),
        ← F.add_assoc a, ← F.add_assoc a, F.add_neg, F.zero_add, F.add_neg]

theorem evalPoly_polyScale {R : Type} (F : Field R) (s : R) (p : List R) (x : R) :
    evalPoly F (polyScale F s p) x = F.mul s (evalPoly F p x) := by
  induction p with
  | nil => simp [polyScale, evalPoly, F.mul_zero]
  | cons a ps ih =>
    simp only [polyScale, evalPoly, ih, F.mul_add]
    rw [← F.mul_assoc, F.mul_comm x s, F.mul_assoc]

theorem evalPoly_polyMulLin {R : Type} (F : Field R) (r : R) (p : List R) (x : R) :
    evalPoly F (polyMulLin F r p) x = F.mul (F.sub x r) (evalPoly F p x) := by
  unfold polyMulLin Field.sub
  rw [evalPoly_polyAdd, evalPoly_polyScale]
  simp only [evalPoly, F.zero_add]
  rw [F.add_mul]

theorem polyAdd_length_le {R : Type} (F : Field R) (p q : List R) :
    (polyAdd F p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b qs =>
      simp only [polyAdd, List.length_cons]
      have h := ih qs
      omega

theorem polyScale_length {R : Type} (F : Field R) (s : R) (p : List R) :
    (polyScale F s p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [polyScale, ih]

theorem polyNeg_length {R : Type} (F : Field R) (p : List R) :
    (polyNeg F p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [polyNeg, ih]

theorem polyMulLin_length_le {R : Type} (F : Field R) (r : R) (p : List R) :
    (polyMulLin F r p).length ≤ p.length + 1 := by
  unfold polyMulLin
  have h := polyAdd_length_le F (F.zero :: p) (polyScale F (F.neg r) p)
  rw [List.length_cons, polyScale_length] at h
  omega

/-! ### Ruffini Synthetic Division & Root-Count Bound -/

/-- Ruffini synthetic division of `p` by `(x - r)`: returns `(quotient, remainder)`. -/
def ruffiniDiv {R : Type} (F : Field R) (r : R) : List R → List R × R
  | [] => ([], F.zero)
  | c :: cs =>
    let (q, rem) := ruffiniDiv F r cs
    (rem :: q, F.add c (F.mul r rem))

theorem ruffiniDiv_spec {R : Type} (F : Field R) (r : R) (p : List R) :
    (ruffiniDiv F r p).2 = evalPoly F p r ∧
    (ruffiniDiv F r p).1.length = p.length ∧
    (∀ x, evalPoly F p x = F.add (F.mul (F.sub x r) (evalPoly F (ruffiniDiv F r p).1 x))
      (ruffiniDiv F r p).2) := by
  induction p with
  | nil =>
    refine ⟨rfl, rfl, fun x => ?_⟩
    simp only [ruffiniDiv, evalPoly, F.mul_zero, F.zero_add]
  | cons c cs ih =>
    obtain ⟨hrem, hlen, heval⟩ := ih
    simp only [ruffiniDiv, evalPoly]
    refine ⟨?_, ?_, fun x => ?_⟩
    · rw [hrem]
    · simp [hlen]
    · -- `c + x * ((x - r) * Q(x) + R) = (x - r) * (R + x * Q(x)) + (c + r * R)`
      rw [heval x]
      let Q := evalPoly F (ruffiniDiv F r cs).1 x
      let rem := (ruffiniDiv F r cs).2
      change F.add c (F.mul x (F.add (F.mul (F.sub x r) Q) rem)) =
        F.add (F.mul (F.sub x r) (F.add rem (F.mul x Q))) (F.add c (F.mul r rem))
      have h1 : F.mul (F.sub x r) rem = F.sub (F.mul x rem) (F.mul r rem) := by
        unfold Field.sub; rw [F.add_mul, F.neg_mul]
      have h2 : F.add (F.mul (F.sub x r) rem) (F.mul r rem) = F.mul x rem := by
        rw [h1]; unfold Field.sub
        rw [F.add_assoc, F.neg_add, F.add_zero]
      rw [F.mul_add, F.mul_add]
      have hcomm : F.mul x (F.mul (F.sub x r) Q) = F.mul (F.sub x r) (F.mul x Q) := by
        rw [← F.mul_assoc, F.mul_comm x (F.sub x r), F.mul_assoc]
      have add4 : ∀ u v w t : R, F.add u (F.add v (F.add w t)) = F.add (F.add w v) (F.add u t) := by
        intro u v w t
        rw [F.add_comm w v, ← F.add_assoc v w t, ← F.add_assoc u, F.add_comm u (F.add v w),
            F.add_assoc (F.add v w) u t]
      rw [hcomm, ← h2]
      exact add4 c (F.mul (F.sub x r) (F.mul x Q)) (F.mul (F.sub x r) rem) (F.mul r rem)

theorem ruffiniDiv_last_zero {R : Type} (F : Field R) (r : R) (p : List R) :
    ∃ q : List R, q.length + 1 ≤ p.length + 1 ∧
      (∀ x, evalPoly F q x = evalPoly F (ruffiniDiv F r p).1 x) ∧
      (p ≠ [] → q.length + 1 = p.length) := by
  induction p with
  | nil => exact ⟨[], Nat.le_refl _, fun _ => rfl, fun h => absurd rfl h⟩
  | cons c cs ih =>
    cases cs with
    | nil =>
      refine ⟨[], by simp, fun x => ?_, fun _ => rfl⟩
      simp [ruffiniDiv, evalPoly, F.mul_zero, F.add_zero]
    | cons c2 cs2 =>
      obtain ⟨q, _, hq, hlen⟩ := ih
      have hne : c2 :: cs2 ≠ [] := List.cons_ne_nil _ _
      have hqlen := hlen hne
      simp only [List.length_cons] at hqlen
      refine ⟨(ruffiniDiv F r (c2 :: cs2)).2 :: q, by simp; omega, fun x => ?_, by simp; omega⟩
      simp [ruffiniDiv, evalPoly, hq x]

/-- **Root-Count Uniqueness Theorem**:
    If a polynomial `p` of length `≤ xs.length` vanishes at every point of a `Nodup`
    list `xs`, then `evalPoly F p x = F.zero` for ALL `x : R`. -/
theorem poly_zero_of_roots {R : Type} (F : Field R) (xs : List R) (hnd : xs.Nodup)
    (p : List R) (hlen : p.length ≤ xs.length) (hroots : ∀ a ∈ xs, evalPoly F p a = F.zero) :
    ∀ x : R, evalPoly F p x = F.zero := by
  induction xs generalizing p with
  | nil =>
    simp only [List.length_nil] at hlen
    have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp; intro _; rfl
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    cases p with
    | nil => intro _; rfl
    | cons c cs =>
      have hspec := ruffiniDiv_spec F r (c :: cs)
      obtain ⟨q, _, hqeval, hqlen⟩ := ruffiniDiv_last_zero F r (c :: cs)
      have hqlen' : q.length ≤ rs.length := by
        have h := hqlen (List.cons_ne_nil c cs); simp only [List.length_cons] at hlen h; omega
      have hrem0 : (ruffiniDiv F r (c :: cs)).2 = F.zero := by
        rw [hspec.1]; exact hroots r List.mem_cons_self
      have hfact : ∀ x, evalPoly F (c :: cs) x = F.mul (F.sub x r) (evalPoly F q x) := by
        intro x; rw [hspec.2.2 x, hrem0, F.add_zero, hqeval x]
      have hqroots : ∀ a ∈ rs, evalPoly F q a = F.zero := by
        intro a ha
        have hpa := hroots a (List.mem_cons_of_mem r ha)
        rw [hfact a] at hpa
        rcases F.mul_eq_zero hpa with hsub | hqa
        · have har : a = r := F.sub_eq_zero_iff.mp hsub
          subst har; exact absurd ha hnd.1
        · exact hqa
      have hq0 := ih hnd.2 q hqlen' hqroots
      intro x; rw [hfact x, hq0 x, F.mul_zero]

/-! ### Explicit Lagrange Interpolation -/

/-- Product `∏_{b ∈ bs} (x - b)` as a coefficient list. -/
def prodLin {R : Type} (F : Field R) : List R → List R
  | [] => [F.one]
  | b :: bs => polyMulLin F b (prodLin F bs)

theorem prodLin_length_le {R : Type} (F : Field R) (bs : List R) :
    (prodLin F bs).length ≤ bs.length + 1 := by
  induction bs with
  | nil => exact Nat.le_refl 1
  | cons b bs ih =>
    have h := polyMulLin_length_le F b (prodLin F bs)
    simp only [prodLin, List.length_cons]; omega

theorem evalPoly_prodLin_zero_of_mem {R : Type} (F : Field R) (bs : List R) {a : R} (ha : a ∈ bs) :
    evalPoly F (prodLin F bs) a = F.zero := by
  induction bs with
  | nil => cases ha
  | cons b bs ih =>
    simp only [prodLin, evalPoly_polyMulLin]
    rcases List.mem_cons.mp ha with rfl | hbs
    · rw [F.sub_self, F.zero_mul]
    · rw [ih hbs, F.mul_zero]

theorem evalPoly_prodLin_ne_zero_of_not_mem {R : Type} (F : Field R) (bs : List R) {a : R}
    (ha : a ∉ bs) : evalPoly F (prodLin F bs) a ≠ F.zero := by
  induction bs with
  | nil =>
    simp only [prodLin, evalPoly, F.mul_zero, F.add_zero]
    exact Ne.symm F.zero_ne_one
  | cons b bs ih =>
    simp only [prodLin, evalPoly_polyMulLin]
    intro h0
    rcases F.mul_eq_zero h0 with hsub | hrest
    · have hab : a = b := F.sub_eq_zero_iff.mp hsub
      exact ha (hab ▸ List.mem_cons_self)
    · exact ih (fun hm => ha (List.mem_cons_of_mem b hm)) hrest

/-- Remove a single element `a` from a list using `DecidableEq`. -/
def removeEl {R : Type} [DecidableEq R] (a : R) : List R → List R
  | [] => []
  | b :: bs => if b = a then removeEl a bs else b :: removeEl a bs

theorem mem_removeEl {R : Type} [DecidableEq R] {a x : R} {l : List R} :
    x ∈ removeEl a l ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp [removeEl]
  | cons b bs ih =>
    simp only [removeEl]
    by_cases hba : b = a
    · subst hba; simp only [↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd rfl h2
        · exact ⟨h1, h2⟩
    · simp only [hba, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h; rcases h with rfl | ⟨hm, hne⟩
        · exact ⟨Or.inl rfl, hba⟩
        · exact ⟨Or.inr hm, hne⟩
      · rintro ⟨rfl | hm, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hne⟩

theorem removeEl_length_of_mem {R : Type} [DecidableEq R] {a : R} {l : List R}
    (hnd : l.Nodup) (hm : a ∈ l) : (removeEl a l).length + 1 = l.length := by
  induction l with
  | nil => cases hm
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    simp only [removeEl]
    by_cases hba : b = a
    · subst hba
      have hnot : ∀ (m : List R), b ∉ m → removeEl b m = m := by
        intro m; induction m with
        | nil => intro _; rfl
        | cons c cs ihc =>
          intro hbm
          have hcb : c ≠ b := fun h => hbm (h ▸ List.mem_cons_self)
          simp [removeEl, hcb, ihc (fun h => hbm (List.mem_cons_of_mem c h))]
      simp [hnot bs hnd.1]
    · simp only [hba, ↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp hm with rfl | hbs
      · exact absurd rfl hba
      · have := ih hnd.2 hbs; omega

/-- Lagrange interpolating polynomial for `xs` with target values `ys`. -/
def lagrangePoly {R : Type} [DecidableEq R] (F : Field R) (xs : List R) (ys : R → R) : List R :=
  xs.foldl (fun acc a =>
    let basis := prodLin F (removeEl a xs)
    let denom := evalPoly F basis a
    polyAdd F acc (polyScale F (F.mul (ys a) (F.inv denom)) basis)) []

theorem lagrangePoly_length_le {R : Type} [DecidableEq R] (F : Field R)
    (xs : List R) (hnd : xs.Nodup) (ys : R → R) :
    (lagrangePoly F xs ys).length ≤ xs.length := by
  unfold lagrangePoly
  have aux : ∀ (l : List R) (acc : List R),
      (∀ a ∈ l, a ∈ xs) → acc.length ≤ xs.length →
      (l.foldl (fun acc a =>
        let basis := prodLin F (removeEl a xs)
        let denom := evalPoly F basis a
        polyAdd F acc (polyScale F (F.mul (ys a) (F.inv denom)) basis)) acc).length ≤ xs.length := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a rest ih =>
      intro acc hsub hacc
      simp only [List.foldl_cons]
      apply ih _ (fun b hb => hsub b (List.mem_cons_of_mem a hb))
      have ha : a ∈ xs := hsub a List.mem_cons_self
      have hrem := removeEl_length_of_mem hnd ha
      have hprod := prodLin_length_le F (removeEl a xs)
      have hadd := polyAdd_length_le F acc
        (polyScale F (F.mul (ys a) (F.inv (evalPoly F (prodLin F (removeEl a xs)) a)))
          (prodLin F (removeEl a xs)))
      rw [polyScale_length] at hadd
      omega
  exact aux xs [] (fun _ h => h) (Nat.zero_le _)

/-- **Lagrange Interpolation Theorem**:
    For any `Nodup` list `xs` and values `ys`, `lagrangePoly F xs ys` evaluates to
    `ys x` at every `x ∈ xs`. -/
theorem lagrange_interpolates {R : Type} [DecidableEq R] (F : Field R)
    (xs : List R) (hnd : xs.Nodup) (ys : R → R) :
    ∀ x ∈ xs, evalPoly F (lagrangePoly F xs ys) x = ys x := by
  intro x hx
  unfold lagrangePoly
  have hterm : ∀ a ∈ xs,
      evalPoly F (polyScale F (F.mul (ys a) (F.inv (evalPoly F (prodLin F (removeEl a xs)) a)))
        (prodLin F (removeEl a xs))) x =
      if a = x then ys x else F.zero := by
    intro a _
    rw [evalPoly_polyScale]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte]
      have hnot : a ∉ removeEl a xs := by rw [mem_removeEl]; intro h; exact h.2 rfl
      have hne := evalPoly_prodLin_ne_zero_of_not_mem F (removeEl a xs) hnot
      rw [F.mul_assoc, F.inv_mul hne, F.mul_one]
    · simp only [hax, ↓reduceIte]
      have hmem : x ∈ removeEl a xs := mem_removeEl.mpr ⟨hx, Ne.symm hax⟩
      rw [evalPoly_prodLin_zero_of_mem F (removeEl a xs) hmem, F.mul_zero]
  have aux : ∀ (l : List R) (acc : List R),
      l.Nodup → (∀ a ∈ l, a ∈ xs) →
      evalPoly F (l.foldl (fun acc a =>
        let basis := prodLin F (removeEl a xs)
        let denom := evalPoly F basis a
        polyAdd F acc (polyScale F (F.mul (ys a) (F.inv denom)) basis)) acc) x =
      F.add (evalPoly F acc x) (if x ∈ l then ys x else F.zero) := by
    intro l
    induction l with
    | nil => intro acc _ _; simp [F.add_zero]
    | cons a rest ih =>
      intro acc hndl hsub
      rw [List.nodup_cons] at hndl
      simp only [List.foldl_cons]
      rw [ih _ hndl.2 (fun b hb => hsub b (List.mem_cons_of_mem a hb))]
      rw [evalPoly_polyAdd, hterm a (hsub a List.mem_cons_self)]
      by_cases hax : a = x
      · subst hax
        simp only [↓reduceIte, hndl.1, List.mem_cons_self, F.add_zero]
      · simp only [hax, ↓reduceIte, F.add_zero, List.mem_cons, Ne.symm hax, false_or]
  rw [aux xs [] hnd (fun _ h => h)]
  simp [evalPoly, hx, F.zero_add]

/-! ### Shamir's Secret Sharing: Exact `t`-Reconstruction & `(t-1)`-Perfect Secrecy -/

/-- **Shamir `t`-Reconstruction Theorem (1979)**:
    If `P` is a secret polynomial of length `≤ t` (degree `< t`) with secret `s = P(0)`,
    then Lagrange interpolation from ANY `t` distinct shares `(a, P(a))` (`a ∈ xs`)
    recovers the exact secret `s = P(0)`. -/
theorem shamir_t_reconstruction {R : Type} [DecidableEq R] (F : Field R)
    (P : List R) (xs : List R) (hnd : xs.Nodup) (hdeg : P.length ≤ xs.length) :
    evalPoly F (lagrangePoly F xs (evalPoly F P)) F.zero = evalPoly F P F.zero := by
  let L := lagrangePoly F xs (evalPoly F P)
  let diff := polyAdd F L (polyNeg F P)
  have hdiff_len : diff.length ≤ xs.length := by
    have hL : L.length ≤ xs.length := lagrangePoly_length_le F xs hnd (evalPoly F P)
    have h1 : diff.length ≤ max L.length (polyNeg F P).length := polyAdd_length_le F L (polyNeg F P)
    rw [polyNeg_length] at h1
    omega
  have hdiff_roots : ∀ a ∈ xs, evalPoly F diff a = F.zero := by
    intro a ha
    show evalPoly F (polyAdd F L (polyNeg F P)) a = F.zero
    rw [evalPoly_polyAdd, evalPoly_polyNeg, lagrange_interpolates F xs hnd (evalPoly F P) a ha]
    exact F.add_neg _
  have h0 := poly_zero_of_roots F xs hnd diff hdiff_len hdiff_roots F.zero
  show evalPoly F L F.zero = evalPoly F P F.zero
  have hsub : F.sub (evalPoly F L F.zero) (evalPoly F P F.zero) = F.zero := by
    unfold Field.sub
    rw [← evalPoly_polyNeg, ← evalPoly_polyAdd]
    exact h0
  exact F.sub_eq_zero_iff.mp hsub

/-- **Shamir `(t - 1)`-Perfect Secrecy Theorem (1979)**:
    Given any `t - 1` distinct nonzero evaluation points `xs` (`0 ∉ xs`, `xs.Nodup`),
    any observed share values `ys`, and ANY candidate secret `s' : R`, there exists a
    degree-`< t` polynomial `P'` (length `≤ xs.length + 1`) satisfying `P'(0) = s'` and
    `P'(a) = ys a` for all `a ∈ xs`, and every such polynomial agrees identically on `R`.
    Hence `t - 1` shares reveal zero information about the secret. -/
theorem shamir_perfect_secrecy {R : Type} [DecidableEq R] (F : Field R)
    (xs : List R) (hnd : xs.Nodup) (h0 : F.zero ∉ xs) (ys : R → R) (s' : R) :
    ∃ P' : List R,
      P'.length ≤ xs.length + 1 ∧
      evalPoly F P' F.zero = s' ∧
      (∀ a ∈ xs, evalPoly F P' a = ys a) ∧
      (∀ Q : List R, Q.length ≤ xs.length + 1 →
        evalPoly F Q F.zero = s' → (∀ a ∈ xs, evalPoly F Q a = ys a) →
        ∀ x : R, evalPoly F Q x = evalPoly F P' x) := by
  let pts := F.zero :: xs
  have hpts_nd : pts.Nodup := List.nodup_cons.mpr ⟨h0, hnd⟩
  let vals : R → R := fun a => if a = F.zero then s' else ys a
  let P' := lagrangePoly F pts vals
  refine ⟨P', ?_, ?_, ?_, ?_⟩
  · have h := lagrangePoly_length_le F pts hpts_nd vals
    simpa [pts] using h
  · have h := lagrange_interpolates F pts hpts_nd vals F.zero List.mem_cons_self
    simpa [vals] using h
  · intro a ha
    have hne : a ≠ F.zero := fun h => h0 (h ▸ ha)
    have h := lagrange_interpolates F pts hpts_nd vals a (List.mem_cons_of_mem F.zero ha)
    simpa [vals, hne] using h
  · intro Q hQlen hQ0 hQxs x
    let diff := polyAdd F Q (polyNeg F P')
    have hP'len : P'.length ≤ pts.length := lagrangePoly_length_le F pts hpts_nd vals
    have hdiff_len : diff.length ≤ pts.length := by
      have h1 : diff.length ≤ max Q.length (polyNeg F P').length := polyAdd_length_le F Q (polyNeg F P')
      rw [polyNeg_length] at h1
      simp only [pts, List.length_cons] at hP'len ⊢
      omega
    have hdiff_roots : ∀ a ∈ pts, evalPoly F diff a = F.zero := by
      intro a ha
      show evalPoly F (polyAdd F Q (polyNeg F P')) a = F.zero
      rw [evalPoly_polyAdd, evalPoly_polyNeg]
      rcases List.mem_cons.mp ha with rfl | haxs
      · have hP0 := lagrange_interpolates F pts hpts_nd vals F.zero List.mem_cons_self
        simp only [vals, ↓reduceIte] at hP0
        rw [hQ0, hP0, F.add_neg]
      · have hne : a ≠ F.zero := fun h => h0 (h ▸ haxs)
        have hPa := lagrange_interpolates F pts hpts_nd vals a (List.mem_cons_of_mem F.zero haxs)
        simp only [vals, hne, ↓reduceIte] at hPa
        rw [hQxs a haxs, hPa, F.add_neg]
    have hzero := poly_zero_of_roots F pts hpts_nd diff hdiff_len hdiff_roots x
    have hsub : F.sub (evalPoly F Q x) (evalPoly F P' x) = F.zero := by
      unfold Field.sub; rw [← evalPoly_polyNeg, ← evalPoly_polyAdd]; exact hzero
    exact F.sub_eq_zero_iff.mp hsub

#print axioms lagrange_interpolates
#print axioms shamir_t_reconstruction
#print axioms shamir_perfect_secrecy

end ComplexityTheory.ShamirSecretSharing
