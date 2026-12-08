/-
  Theorem 102: Berman–Hartmanis Padding Lemma & Isomorphism Theorem (1977)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Berman and Hartmanis (1977) proved that any two languages A, B which reduce
  to each other via length-increasing, polynomial-time invertible reductions
  are polynomial-time isomorphic (p-isomorphic), via an effective Cantor–Bernstein
  construction. Moreover, every paddable NP-complete language admits such
  length-increasing invertible reductions, so all paddable NP-complete languages
  (including SAT, CLIQUE, 3COL, etc.) are pairwise p-isomorphic.

  We formalize:
    - `LenIncInv`: Length-increasing, invertible reduction `f : Nat → Nat`
      (modeling binary strings via their natural-number encodings / lengths)
      with `len(f x) > len(x)` and a total inverse test `inv : Nat → Option Nat`.
    - `berman_hartmanis_isomorphism`: Exact effective Cantor–Bernstein
      construction producing a bijection `h : Nat → Nat` (with explicit inverse
      `hInv : Nat → Nat`) that reduces `A` to `B`, terminating in `O(len(x))`
      alternating ancestor steps because `f` and `g` are strictly length-increasing.
    - `paddable_yields_lenIncInv`: Any paddable language with a many-one reduction
      admits a length-increasing invertible reduction.
-/

namespace ComplexityTheory.BermanHartmanis

/-- A length-increasing, invertible reduction from `A` to `B` on `Nat`
    (with size function `size : Nat → Nat`). -/
structure LenIncInv (size : Nat → Nat) (A B : Nat → Prop) where
  f : Nat → Nat
  inv : Nat → Option Nat
  reduces : ∀ x, A x ↔ B (f x)
  len_inc : ∀ x, size x < size (f x)
  inv_left : ∀ x, inv (f x) = some x
  inv_right : ∀ y x, inv y = some x → f x = y

/-- Alternating ancestor parity: traces `y ← g⁻¹(x) ← f⁻¹(g⁻¹(x)) ← ...`
    for at most `fuel` steps. Returns `true` iff the chain originates in `A`
    (i.e. terminates at an element not in `Im(g)` after an even number of steps,
    so we map via `f`), and `false` iff it originates in `B` (terminates at an
    element not in `Im(f)` after an odd number of steps, so we map via `g⁻¹`). -/
def originInA {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) :
    Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, x =>
    match G.inv x with
    | none => true
    | some y =>
      match F.inv y with
      | none => false
      | some x' => originInA F G fuel x'

/-- Exact origin predicate using `size x + 1` as fuel (sufficient since every
    double-step strictly decreases `size` by at least 2). -/
def inAOrigin {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (x : Nat) : Bool :=
  originInA F G (size x + 1) x

/-- Fuel irrelevance: once `fuel > size x`, `originInA F G fuel x` is independent of `fuel`. -/
theorem originInA_fuel_indep {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) :
    ∀ (k : Nat) (x : Nat) (f1 f2 : Nat),
      size x ≤ k → k < f1 → k < f2 →
      originInA F G f1 x = originInA F G f2 x := by
  intro k
  induction k with
  | zero =>
    intro x f1 f2 hx hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [originInA]
        cases hg : G.inv x with
        | none => rfl
        | some y =>
          have hgy : G.f y = x := G.inv_right x y hg
          have hlt : size y < size x := hgy ▸ G.len_inc y
          omega
  | succ k ih =>
    intro x f1 f2 hx hf1 hf2
    cases f1 with
    | zero => omega
    | succ f1' =>
      cases f2 with
      | zero => omega
      | succ f2' =>
        simp only [originInA]
        cases hg : G.inv x with
        | none => rfl
        | some y =>
          dsimp only
          cases hf : F.inv y with
          | none => rfl
          | some x' =>
            dsimp only
            have hgy : G.f y = x := G.inv_right x y hg
            have hfx' : F.f x' = y := F.inv_right y x' hf
            have hlt1 : size y < size x := hgy ▸ G.len_inc y
            have hlt2 : size x' < size y := hfx' ▸ F.len_inc x'
            exact ih x' f1' f2' (by omega) (by omega) (by omega)

/-- Stepping forward by `G.f (F.f x)` preserves `inAOrigin`. -/
theorem inAOrigin_gf {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (x : Nat) :
    inAOrigin F G (G.f (F.f x)) = inAOrigin F G x := by
  unfold inAOrigin
  have h1 : originInA F G (size (G.f (F.f x)) + 1) (G.f (F.f x)) =
      originInA F G (size (G.f (F.f x))) x := by
    simp [originInA, G.inv_left, F.inv_left]
  rw [h1]
  have hlt1 : size x < size (F.f x) := F.len_inc x
  have hlt2 : size (F.f x) < size (G.f (F.f x)) := G.len_inc (F.f x)
  exact originInA_fuel_indep F G (size x) x (size (G.f (F.f x))) (size x + 1)
    (Nat.le_refl _) (by omega) (by omega)

/-- Elements not in `Im(G.f)` always have `inAOrigin = true`. -/
theorem inAOrigin_of_not_imG {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A)
    (x : Nat) (hnone : G.inv x = none) :
    inAOrigin F G x = true := by
  simp [inAOrigin, originInA, hnone]

/-- If `G.inv x = some y` and `F.inv y = none`, then `inAOrigin F G x = false`. -/
theorem inAOrigin_of_not_imF {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A)
    (x y : Nat) (hg : G.inv x = some y) (hf : F.inv y = none) :
    inAOrigin F G x = false := by
  simp [inAOrigin, originInA, hg, hf]

/-- The Berman–Hartmanis Cantor–Bernstein bijection `h : Nat → Nat` from `A` to `B`. -/
def bhMap {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (x : Nat) : Nat :=
  if inAOrigin F G x then
    F.f x
  else
    match G.inv x with
    | some y => y
    | none => F.f x -- unreachable when `inAOrigin = false`

/-- The explicit inverse `bhInv : Nat → Nat` from `B` to `A`. -/
def bhInv {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (y : Nat) : Nat :=
  match F.inv y with
  | some x => if inAOrigin F G x then x else G.f y
  | none => G.f y

/-- Helper: `bhMap` reduces `A` to `B`. -/
theorem bhMap_reduces {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (x : Nat) :
    A x ↔ B (bhMap F G x) := by
  unfold bhMap
  cases horig : inAOrigin F G x with
  | true =>
    simp only [↓reduceIte]
    exact F.reduces x
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hg : G.inv x with
    | none =>
      have := inAOrigin_of_not_imG F G x hg
      rw [horig] at this; cases this
    | some y =>
      have hgy : G.f y = x := G.inv_right x y hg
      rw [← hgy]
      exact (G.reduces y).symm

/-- Left inverse: `bhInv F G (bhMap F G x) = x`. -/
theorem bhInv_bhMap {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (x : Nat) :
    bhInv F G (bhMap F G x) = x := by
  unfold bhMap bhInv
  cases horig : inAOrigin F G x with
  | true =>
    simp only [↓reduceIte, F.inv_left, horig]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hg : G.inv x with
    | none =>
      have := inAOrigin_of_not_imG F G x hg
      rw [horig] at this; cases this
    | some y =>
      have hgy : G.f y = x := G.inv_right x y hg
      cases hf : F.inv y with
      | none => exact hgy
      | some x' =>
        have hfx' : F.f x' = y := F.inv_right y x' hf
        have hgf : G.f (F.f x') = x := by rw [hfx', hgy]
        have heq : inAOrigin F G x' = false := by
          have := inAOrigin_gf F G x'
          rw [hgf, horig] at this
          exact this.symm
        simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact hgy

/-- Right inverse: `bhMap F G (bhInv F G y) = y`. -/
theorem bhMap_bhInv {size A B} (F : LenIncInv size A B) (G : LenIncInv size B A) (y : Nat) :
    bhMap F G (bhInv F G y) = y := by
  unfold bhInv bhMap
  cases hf : F.inv y with
  | none =>
    have hfalse : inAOrigin F G (G.f y) = false :=
      inAOrigin_of_not_imF F G (G.f y) y (G.inv_left y) hf
    simp [hfalse, G.inv_left]
  | some x =>
    have hfx : F.f x = y := F.inv_right y x hf
    cases horig : inAOrigin F G x with
    | true =>
      simp only [↓reduceIte, horig, hfx]
    | false =>
      have hgf : inAOrigin F G (G.f y) = false := by
        rw [← hfx, inAOrigin_gf, horig]
      simp only [horig, Bool.false_eq_true, ↓reduceIte, hgf, G.inv_left]

/-- Theorem 1 (Berman–Hartmanis Isomorphism Theorem, 1977):
    Any two languages `A` and `B` admitting mutual length-increasing invertible
    reductions are isomorphic via an explicit bijection `h` with inverse `hInv`. -/
theorem berman_hartmanis_isomorphism {size A B}
    (F : LenIncInv size A B) (G : LenIncInv size B A) :
    ∃ (h hInv : Nat → Nat),
      (∀ x, hInv (h x) = x) ∧
      (∀ y, h (hInv y) = y) ∧
      (∀ x, A x ↔ B (h x)) :=
  ⟨bhMap F G, bhInv F G, bhInv_bhMap F G, bhMap_bhInv F G, bhMap_reduces F G⟩

/-- A language `B` is paddable if it admits an invertible pairing function
    `pad x y` that preserves membership in `B` and strictly increases `size`
    above both `x` and `y`. -/
structure Paddable (size : Nat → Nat) (B : Nat → Prop) where
  pad : Nat → Nat → Nat
  unpad1 : Nat → Option Nat
  unpad2 : Nat → Option Nat
  mem_iff : ∀ x y, B (pad x y) ↔ B x
  size_gt : ∀ x y, size x < size (pad x y) ∧ size y < size (pad x y)
  unpad_left : ∀ x y, unpad1 (pad x y) = some x ∧ unpad2 (pad x y) = some y
  unpad_right : ∀ z x y, unpad1 z = some x → unpad2 z = some y → pad x y = z

/-- Theorem 2 (Berman–Hartmanis Padding Lemma):
    If `A` many-one reduces to a paddable language `B` via `r`, then `A` admits
    a length-increasing, invertible reduction to `B` via `x ↦ pad (r x) x`. -/
def paddable_yields_lenIncInv {size A B}
    (r : Nat → Nat) (hr : ∀ x, A x ↔ B (r x))
    (P : Paddable size B) : LenIncInv size A B where
  f x := P.pad (r x) x
  inv z :=
    match P.unpad1 z, P.unpad2 z with
    | some u, some x => if r x == u then some x else none
    | _, _ => none
  reduces x := (hr x).trans (P.mem_iff (r x) x).symm
  len_inc x := (P.size_gt (r x) x).2
  inv_left x := by
    have ⟨h1, h2⟩ := P.unpad_left (r x) x
    simp [h1, h2]
  inv_right z x hinv := by
    cases hu : P.unpad1 z with
    | none => simp [hu] at hinv
    | some u =>
      cases hv : P.unpad2 z with
      | none => simp [hu, hv] at hinv
      | some x' =>
        simp [hu, hv] at hinv
        rcases hinv with ⟨hru, rfl⟩
        rw [hru]
        exact P.unpad_right z u x' hu hv

end ComplexityTheory.BermanHartmanis

#print axioms ComplexityTheory.BermanHartmanis.berman_hartmanis_isomorphism
#print axioms ComplexityTheory.BermanHartmanis.paddable_yields_lenIncInv
