/-!
# The Exponential-Length Hadamard PCP (NP ⊆ PCP(poly(n), O(1)))

Authors of the original theorems:
  - Sanjeev Arora, Carsten Lund, Rajeev Motwani, Madhu Sudan, and Mario Szegedy (1992/1998),
    "Proof Verification and the Hardness of Approximation Problems"
  - Manuel Blum, Michael Luby, and Ronitt Rubinfeld (1990), "Self-Testing/Correcting"
  - Rūsiņš Freivalds (1979), "Fast Probabilistic Algorithms"

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Building directly on BLR Linearity Testing (Theorem 19), we formalize the three
remaining constant-query verification primitives of the ALMSS Hadamard PCP over $\mathbb{F}_2$:

1. **Local Self-Correction (`self_correct_soundness`)**:
   If a proof table `f : List Bool → Bool` agrees with a linear function
   `ℓ(x) = ⟨u, x⟩` on all but `D` inputs in `{0, 1}^n`, then for **every**
   query point `x ∈ {0, 1}^n`, the 2-query self-corrector `f(r) ⊕ f(x ⊕ r)`
   fails to output `ℓ(x)` on at most `2 * D` choices of `r ∈ {0, 1}^n`.

2. **Outer-Product Consistency Test (`outer_product_completeness`, `outer_product_soundness`)**:
   To verify that a quadratic Walsh–Hadamard table encodes `W = u ⊗ u`, the PCP
   verifier samples random `r, s ∈ {0, 1}^n` and checks `⟨r, W s⟩ = ⟨r, u⟩ ∧ ⟨s, u⟩`.
   - **Completeness**: If `W = u ⊗ u`, the test accepts on **all** `4^n` pairs `(r, s)`.
   - **Soundness**: If `W ≠ u ⊗ u`, the test rejects on at least `4^n / 4` pairs
     (`4 * failCount ≥ 2^n * 2^n`, i.e. rejection probability `≥ 1/4`).

3. **Random Linear Combination Quadratic-Equation Test (`quad_system_completeness`, `quad_system_soundness`)**:
   Given `m` Boolean quadratic constraints `lhs k = rhs k` (`k ∈ Fin m`), taking a
   random linear combination `c ∈ {0, 1}^m`:
   - Accepts with probability `1` if all `m` equations hold.
   - Rejects with **exact** probability `1/2` (`2 * failCount = 2^m`) if any equation fails.
-/

namespace ComplexityTheory.HadamardPCP

/-! ## Section 1: Hypercube Enumeration, XOR, and $\mathbb{F}_2$ Inner Product -/

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allVecs n).map (false :: ·) ++ (allVecs n).map (true :: ·)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [allVecs, ih, Nat.pow_succ]; omega

def vXor : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => (xor a b) :: vXor as bs

def dot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (dot as bs)

def countP {α : Type} (ls : List α) (p : α → Bool) : Nat :=
  ls.foldl (fun acc x => acc + if p x then 1 else 0) 0

private theorem foldl_countP_shift {α : Type} (ls : List α) (p : α → Bool) (init : Nat) :
    ls.foldl (fun acc x => acc + if p x then 1 else 0) init = init + countP ls p := by
  induction ls generalizing init with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [countP, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + if p x then 1 else 0), ih (if p x then 1 else 0)]; omega

theorem countP_nil {α : Type} (p : α → Bool) : countP [] p = 0 := rfl

theorem countP_cons {α : Type} (x : α) (xs : List α) (p : α → Bool) :
    countP (x :: xs) p = (if p x then 1 else 0) + countP xs p := by
  simp only [countP, List.foldl_cons, Nat.zero_add]
  exact foldl_countP_shift xs p (if p x then 1 else 0)

theorem countP_append {α : Type} (xs ys : List α) (p : α → Bool) :
    countP (xs ++ ys) p = countP xs p + countP ys p := by
  induction xs with
  | nil => simp [countP_nil]
  | cons x xs ih => rw [List.cons_append, countP_cons, countP_cons, ih]; omega

theorem countP_map {α β : Type} (xs : List α) (f : α → β) (p : β → Bool) :
    countP (xs.map f) p = countP xs (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, countP_cons, countP_cons, ih]

theorem countP_congr {α : Type} (xs : List α) (p q : α → Bool) (h : ∀ x ∈ xs, p x = q x) :
    countP xs p = countP xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [countP_cons, countP_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem countP_le_add {α : Type} (xs : List α) (p q r : α → Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true ∨ r x = true) :
    countP xs p ≤ countP xs q + countP xs r := by
  induction xs with
  | nil => simp [countP_nil]
  | cons x xs ih =>
    rw [countP_cons, countP_cons, countP_cons]
    have hrec := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · rcases h x (List.mem_cons_self ..) hp with hq | hr
      · rw [hq]; simp only [↓reduceIte]; omega
      · rw [hr]; simp only [↓reduceIte]; omega

theorem dot_xor_right (u x y : List Bool) (hxy : x.length = y.length) :
    dot u (vXor x y) = xor (dot u x) (dot u y) := by
  induction u generalizing x y with
  | nil => simp [dot]
  | cons a as ih =>
    cases x with
    | nil =>
      cases y with
      | nil => simp [vXor, dot]
      | cons _ _ => simp at hxy
    | cons b bs =>
      cases y with
      | nil => simp at hxy
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
        simp only [vXor, dot, ih bs cs hxy]
        cases a <;> cases b <;> cases c <;> cases dot as bs <;> cases dot as cs <;> rfl

/-- Exact XOR-translation invariance of counting over `allVecs n`. -/
theorem countP_allVecs_vxor (n : Nat) (x : List Bool) (hx : x.length = n) (p : List Bool → Bool) :
    countP (allVecs n) (fun r => p (vXor x r)) = countP (allVecs n) p := by
  induction n generalizing x p with
  | zero =>
    cases x with
    | nil => simp [allVecs, countP_cons, countP_nil, vXor]
    | cons _ _ => simp at hx
  | succ n ih =>
    cases x with
    | nil => simp at hx
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hx
      simp only [allVecs, countP_append, countP_map, vXor]
      cases b
      · simp only [Bool.false_xor]
        rw [ih bs hx (fun u => p (false :: u)), ih bs hx (fun u => p (true :: u))]
      · simp only [Bool.true_xor, Bool.not_false, Bool.not_true]
        rw [ih bs hx (fun u => p (true :: u)), ih bs hx (fun u => p (false :: u)), Nat.add_comm]

/-- Exact half-zero count for any nonzero vector `v` of length `n`:
    `2 * countP (allVecs n) (fun r => dot r v) = 2^n`. -/
theorem dot_nonzero_half (n : Nat) (v : List Bool) (hv : v.length = n) (hnz : ∃ b ∈ v, b = true) :
    2 * countP (allVecs n) (fun r => dot r v) = 2 ^ n := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => rcases hnz with ⟨_, h, _⟩; cases h
    | cons _ _ => simp at hv
  | succ n ih =>
    cases v with
    | nil => simp at hv
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
      simp only [allVecs, countP_append, countP_map, dot]
      cases b
      · have hnz' : ∃ c ∈ bs, c = true := by
          rcases hnz with ⟨c, hc, hct⟩
          rcases List.mem_cons.mp hc with rfl | hm
          · cases hct
          · exact ⟨c, hm, hct⟩
        have hrec := ih bs hv hnz'
        simp only [Bool.and_false, Bool.false_xor, Nat.pow_succ]
        omega
      · -- `b = true`: `false :: u` gives `dot u bs`, `true :: u` gives `!(dot u bs)`
        have hcompl : ∀ (ls : List (List Bool)) (q : List Bool → Bool),
            countP ls q + countP ls (fun u => !(q u)) = ls.length := by
          intro ls q
          induction ls with
          | nil => rfl
          | cons y ys ihy =>
            rw [countP_cons, countP_cons, List.length_cons]
            cases q y <;> simp <;> omega
        have h1 : countP (allVecs n) (fun u => xor (false && true) (dot u bs)) =
            countP (allVecs n) (fun u => dot u bs) := by
          apply countP_congr; intro u _; simp
        have h2 : countP (allVecs n) (fun u => xor (true && true) (dot u bs)) =
            countP (allVecs n) (fun u => !(dot u bs)) := by
          apply countP_congr; intro u _; cases dot u bs <;> rfl
        rw [h1, h2, hcompl (allVecs n) (fun u => dot u bs), allVecs_length, Nat.pow_succ]
        omega

/-! ## Section 2: Local Self-Correction of Walsh–Hadamard Codes -/

/-- Number of inputs in `{0, 1}^n` where `f` disagrees with the linear function `x ↦ dot u x`. -/
def linearDist (n : Nat) (f : List Bool → Bool) (u : List Bool) : Nat :=
  countP (allVecs n) (fun r => f r != dot u r)

/-- **Local Self-Correction Soundness**:
    For any `x ∈ {0, 1}^n`, the 2-query self-corrector `r ↦ xor (f r) (f (vXor x r))`
    fails to return `dot u x` on at most `2 * linearDist n f u` choices of `r ∈ {0, 1}^n`. -/
theorem self_correct_soundness (n : Nat) (f : List Bool → Bool) (u x : List Bool)
    (hx : x.length = n) :
    countP (allVecs n) (fun r => xor (f r) (f (vXor x r)) != dot u x) ≤ 2 * linearDist n f u := by
  have hlen_mem : ∀ (k : Nat) (r : List Bool), r ∈ allVecs k → r.length = k := by
    intro k
    induction k with
    | zero => intro r hr; simp [allVecs] at hr; subst hr; rfl
    | succ m ihm =>
      intro r hr
      simp only [allVecs, List.mem_append, List.mem_map] at hr
      rcases hr with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ihm u hu]
  have h1 : countP (allVecs n) (fun r => xor (f r) (f (vXor x r)) != dot u x) ≤
      countP (allVecs n) (fun r => f r != dot u r) +
      countP (allVecs n) (fun r => f (vXor x r) != dot u (vXor x r)) := by
    apply countP_le_add
    intro r hr_mem hfail
    have hrlen : r.length = n := hlen_mem n r hr_mem
    apply Classical.byContradiction
    intro hneither
    have hq : f r = dot u r := by
      cases hfr : f r <;> cases hdu : dot u r <;> simp_all
    have hr : f (vXor x r) = dot u (vXor x r) := by
      cases hfr : f (vXor x r) <;> cases hdu : dot u (vXor x r) <;> simp_all
    rw [hq, hr, dot_xor_right u x r (by omega)] at hfail
    have hcancel : xor (dot u r) (xor (dot u x) (dot u r)) = dot u x := by
      cases dot u r <;> cases dot u x <;> rfl
    rw [hcancel] at hfail
    simp at hfail
  have hshift := countP_allVecs_vxor n x hx (fun z => f z != dot u z)
  unfold linearDist
  omega

/-! ## Section 3: Outer-Product Consistency Test (Freivalds over $\mathbb{F}_2$) -/

/-- Matrix-vector product `(W * s)` as a `List Bool` of length `n` from row list `W`. -/
def matVecMul (W : List (List Bool)) (s : List Bool) : List Bool :=
  W.map (fun row => dot row s)

/-- Outer product `u ⊗ u` as a list of `n` rows. -/
def outerProd (u : List Bool) : List (List Bool) :=
  u.map (fun ui => u.map (fun uj => ui && uj))

theorem dot_outerProd_mul (u r s : List Bool) :
    dot r (matVecMul (outerProd u) s) = (dot r u && dot s u) := by
  have hrow : ∀ (ui : Bool) (u' s' : List Bool),
      dot (u'.map (fun uj => ui && uj)) s' = (ui && dot s' u') := by
    intro ui u'
    induction u' with
    | nil => intro s'; cases s' <;> simp [dot]
    | cons uj us ih =>
      intro s'
      cases s' with
      | nil => simp [dot]
      | cons sj ss =>
        simp only [List.map_cons, dot, ih ss]
        cases ui <;> cases uj <;> cases sj <;> cases dot ss us <;> rfl
  have hgen : ∀ (v w r' : List Bool),
      dot r' (matVecMul (v.map (fun a => w.map (fun b => a && b))) s) = (dot r' v && dot s w) := by
    intro v w
    induction v with
    | nil => intro r'; cases r' <;> simp [matVecMul, dot]
    | cons a vs ih =>
      intro r'
      cases r' with
      | nil => simp [dot]
      | cons ri rs =>
        change xor (ri && dot (w.map (fun b => a && b)) s)
          (dot rs (matVecMul (vs.map (fun a => w.map (fun b => a && b))) s)) =
          (xor (ri && a) (dot rs vs) && dot s w)
        rw [hrow a w s, ih rs]
        cases ri <;> cases a <;> cases dot rs vs <;> cases dot s w <;> rfl
  exact hgen u u r

/-- **Outer-Product Test Completeness**:
    If `W = outerProd u`, then `⟨r, W s⟩ = ⟨r, u⟩ ∧ ⟨s, u⟩` for **all** `r, s`. -/
theorem outer_product_completeness (u r s : List Bool) :
    dot r (matVecMul (outerProd u) s) = (dot r u && dot s u) :=
  dot_outerProd_mul u r s

def sumNat {α : Type} (ls : List α) (f : α → Nat) : Nat :=
  ls.foldl (fun acc x => acc + f x) 0

private theorem foldl_sumNat_shift {α : Type} (ls : List α) (f : α → Nat) (init : Nat) :
    ls.foldl (fun acc x => acc + f x) init = init + sumNat ls f := by
  induction ls generalizing init with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [sumNat, List.foldl_cons, Nat.zero_add] at ih ⊢
    rw [ih (init + f x), ih (f x)]; omega

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  simp only [sumNat, List.foldl_cons, Nat.zero_add]
  exact foldl_sumNat_shift xs f (f x)

theorem sumNat_le {α : Type} (ls : List α) (f g : α → Nat) (h : ∀ x ∈ ls, f x ≤ g x) :
    sumNat ls f ≤ sumNat ls g := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sumNat_mul_left {α : Type} (ls : List α) (c : Nat) (f : α → Nat) :
    sumNat ls (fun x => c * f x) = c * sumNat ls f := by
  induction ls with
  | nil => simp [sumNat_nil]
  | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem countP_eq_sumNat {α : Type} (ls : List α) (p : α → Bool) :
    countP ls p = sumNat ls (fun x => if p x then 1 else 0) := by
  induction ls with
  | nil => rfl
  | cons x xs ih => rw [countP_cons, sumNat_cons, ih]

/-- **Outer-Product Test Soundness (Freivalds 1/4 Rejection Bound)**:
    If `W` is an `n × n` Boolean matrix with `W ≠ outerProd u` (i.e. some row `i < n`
    of `W` differs from the `i`-th row of `outerProd u`), then the outer-product test
    `⟨r, W s⟩ ≠ ⟨r, u⟩ ∧ ⟨s, u⟩` rejects on at least `4^n / 4` pairs `(r, s)`:
    `4 * failCount ≥ 2^n * 2^n`. -/
theorem outer_product_soundness (n : Nat) (u : List Bool) (W : List (List Bool))
    (hu : u.length = n) (hW_len : W.length = n)
    (hW_rows : ∀ row ∈ W, row.length = n)
    (hne : ∃ (i : Nat) (hi : i < n),
      vXor (W[i]'(by omega)) ((outerProd u)[i]'(by simp [outerProd, hu]; exact hi)) ≠
        List.replicate n false) :
    2 ^ n * 2 ^ n ≤
      4 * sumNat (allVecs n) (fun s =>
        countP (allVecs n) (fun r => dot r (matVecMul W s) != (dot r u && dot s u))) := by
  rcases hne with ⟨i, hi, hrow_ne⟩
  -- Let `d = W[i] ⊕ (outerProd u)[i]` (nonzero of length `n`).
  let rowW := W[i]'(by omega)
  let rowU := (outerProd u)[i]'(by simp [outerProd, hu]; exact hi)
  let d := vXor rowW rowU
  have hd_len : d.length = n := by
    have h1 : rowW.length = n := hW_rows rowW (List.getElem_mem ..)
    have h2 : rowU.length = n := by
      have hmem : rowU ∈ outerProd u := List.getElem_mem ..
      rcases List.mem_map.mp hmem with ⟨ui, _, heq⟩
      rw [← heq, List.length_map, hu]
    have hlen : ∀ (a b : List Bool), a.length = b.length → (vXor a b).length = a.length := by
      intro a
      induction a with
      | nil => intro b _; rfl
      | cons x xs ih =>
        intro b hab; cases b with
        | nil => simp at hab
        | cons y ys => simp only [List.length_cons] at hab ⊢; simp [vXor, ih ys (by omega)]
    rw [hlen rowW rowU (by omega), h1]
  have hd_nz : ∃ b ∈ d, b = true := by
    apply Classical.byContradiction
    intro hall_f
    apply hrow_ne
    have hrep : ∀ (k : Nat) (ls : List Bool), ls.length = k → (∀ b ∈ ls, b = false) →
        ls = List.replicate k false := by
      intro k
      induction k with
      | zero => intro ls hl _; exact List.eq_nil_of_length_eq_zero hl
      | succ k ih =>
        intro ls hl hf
        cases ls with
        | nil => simp at hl
        | cons x xs =>
          have hx : x = false := hf x (List.mem_cons_self ..)
          subst hx
          simp only [List.replicate_succ, List.cons.injEq, true_and]
          exact ih xs (by simp at hl; omega) (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    exact hrep n d hd_len (fun b hb => by
      cases b with
      | false => rfl
      | true => exact absurd ⟨true, hb, rfl⟩ hall_f)
  -- For every `s` where `dot s d = true` (exactly `2^n / 2` such `s`),
  -- the vector `v_s = (W * s) ⊕ ((outerProd u) * s)` is nonzero at entry `i`,
  -- so `dot r v_s = true` (i.e. `dot r (W * s) ≠ dot r u && dot s u`) for exactly `2^n / 2` choices of `r`!
  have hinner : ∀ s ∈ allVecs n,
      (if dot s d then 2 ^ n else 0) ≤
      2 * countP (allVecs n) (fun r => dot r (matVecMul W s) != (dot r u && dot s u)) := by
    intro s _
    by_cases hsd : dot s d = true
    · simp only [hsd, ↓reduceIte]
      let vs := vXor (matVecMul W s) (matVecMul (outerProd u) s)
      have hvs_len : vs.length = n := by
        have h1 : (matVecMul W s).length = n := by simp [matVecMul, hW_len]
        have h2 : (matVecMul (outerProd u) s).length = n := by simp [matVecMul, outerProd, hu]
        have hlen : ∀ (a b : List Bool), a.length = b.length → (vXor a b).length = a.length := by
          intro a; induction a with
          | nil => intro b _; rfl
          | cons x xs ih =>
            intro b hab; cases b with
            | nil => simp at hab
            | cons y ys => simp only [List.length_cons] at hab ⊢; simp [vXor, ih ys (by omega)]
        rw [hlen _ _ (by omega), h1]
      have hvs_nz : ∃ b ∈ vs, b = true := by
        -- Entry `i` of `vs` is `xor (dot rowW s) (dot rowU s) = dot s (vXor rowW rowU) = dot s d = true`!
        have hget : vs[i]'(by omega) = true := by
          have hget_xor : ∀ (a b : List Bool) (j : Nat) (ha : j < a.length) (hb : j < b.length),
              (vXor a b)[j]'(by
                have hmin : ∀ (x y : List Bool), (vXor x y).length = min x.length y.length := by
                  intro x; induction x with
                  | nil => intro y; simp [vXor]
                  | cons x0 xs ih => intro y; cases y <;> simp [vXor, ih]
                rw [hmin]; omega) = xor (a[j]'ha) (b[j]'hb) := by
            intro a
            induction a with
            | nil => intro _ _ ha; simp at ha
            | cons x xs ih =>
              intro b j ha hb
              cases b with
              | nil => simp at hb
              | cons y ys =>
                cases j with
                | zero => rfl
                | succ j' => exact ih ys j' (by simp at ha; omega) (by simp at hb; omega)
          have h1 : i < (matVecMul W s).length := by simp [matVecMul, hW_len]; exact hi
          have h2 : i < (matVecMul (outerProd u) s).length := by simp [matVecMul, outerProd, hu]; exact hi
          rw [hget_xor (matVecMul W s) (matVecMul (outerProd u) s) i h1 h2]
          simp only [matVecMul, List.getElem_map]
          have hdot_comm : ∀ (a b : List Bool), dot a b = dot b a := by
            intro a; induction a with
            | nil => intro b; cases b <;> rfl
            | cons x xs ih =>
              intro b; cases b with
              | nil => rfl
              | cons y ys => simp only [dot, Bool.and_comm, ih ys]
          have hlen_rows : rowW.length = rowU.length := by
            have h1' : rowW.length = n := hW_rows rowW (List.getElem_mem ..)
            have h2' : rowU.length = n := by
              have hmem : rowU ∈ outerProd u := List.getElem_mem ..
              rcases List.mem_map.mp hmem with ⟨ui, _, heq⟩
              rw [← heq, List.length_map, hu]
            omega
          rw [hdot_comm rowW s, hdot_comm rowU s, ← dot_xor_right s rowW rowU hlen_rows]
          exact hsd
        exact ⟨vs[i]'(by omega), List.getElem_mem .., hget⟩
      have hhalf := dot_nonzero_half n vs hvs_len hvs_nz
      have hcongr : countP (allVecs n) (fun r => dot r (matVecMul W s) != (dot r u && dot s u)) =
          countP (allVecs n) (fun r => dot r vs) := by
        apply countP_congr
        intro r _
        rw [← dot_outerProd_mul u r s]
        dsimp [vs]
        have hmlen : (matVecMul W s).length = (matVecMul (outerProd u) s).length := by
          simp [matVecMul, outerProd, hW_len, hu]
        rw [dot_xor_right r (matVecMul W s) (matVecMul (outerProd u) s) hmlen]
      rw [hcongr, hhalf]; exact Nat.le_refl _
    · have hf : dot s d = false := by cases h : dot s d <;> simp_all
      simp [hf]
  have houter := dot_nonzero_half n d hd_len hd_nz
  have hsum := sumNat_le (allVecs n) _ _ hinner
  rw [sumNat_mul_left] at hsum
  have hL : sumNat (allVecs n) (fun s => if dot s d then 2 ^ n else 0) =
      countP (allVecs n) (fun s => dot s d) * 2 ^ n := by
    rw [countP_eq_sumNat]
    have hsc : ∀ (ls : List (List Bool)),
        sumNat ls (fun s => if dot s d then 2 ^ n else 0) =
        sumNat ls (fun s => if dot s d then 1 else 0) * 2 ^ n := by
      intro ls; induction ls with
      | nil => simp [sumNat_nil]
      | cons y ys ihy =>
        rw [sumNat_cons, sumNat_cons, ihy]
        cases dot y d <;> simp [Nat.add_mul]
    exact hsc (allVecs n)
  rw [hL] at hsum
  have hmul := Nat.mul_le_mul_left 2 hsum
  have hL2 : 2 * (countP (allVecs n) (fun s => dot s d) * 2 ^ n) = 2 ^ n * 2 ^ n := by
    calc 2 * (countP (allVecs n) (fun s => dot s d) * 2 ^ n)
        = (2 * countP (allVecs n) (fun s => dot s d)) * 2 ^ n := by ac_rfl
      _ = 2 ^ n * 2 ^ n := by rw [houter]
  have hR2 : 2 * (2 * sumNat (allVecs n) (fun s =>
        countP (allVecs n) (fun r => dot r (matVecMul W s) != (dot r u && dot s u)))) =
      4 * sumNat (allVecs n) (fun s =>
        countP (allVecs n) (fun r => dot r (matVecMul W s) != (dot r u && dot s u))) := by
    change 2 * (2 * _) = (2 * 2) * _; ac_rfl
  rw [hL2, hR2] at hmul
  exact hmul

/-! ## Section 4: Random Linear Combination of Quadratic Equations -/

/-- **Quadratic Equation System Completeness**:
    If `lhs = rhs` (all `m` constraints satisfied), then every random linear combination
    `c ∈ {0, 1}^m` satisfies `dot c lhs = dot c rhs` (0 failures). -/
theorem quad_system_completeness (m : Nat) (lhs rhs : List Bool) (heq : lhs = rhs) :
    countP (allVecs m) (fun c => dot c lhs != dot c rhs) = 0 := by
  subst heq
  have h0 : ∀ (ls : List (List Bool)), countP ls (fun c => dot c lhs != dot c lhs) = 0 := by
    intro ls; induction ls with
    | nil => rfl
    | cons y ys ih =>
      have hhead : (if (dot y lhs != dot y lhs) = true then 1 else 0) = 0 := by simp
      rw [countP_cons, hhead, Nat.zero_add]
      exact ih
  exact h0 (allVecs m)

/-- **Quadratic Equation System Soundness**:
    If `lhs` and `rhs` of length `m` disagree on at least one constraint (`vXor lhs rhs`
    has a `true` entry), then **exactly half** of all `2^m` random linear combinations
    `c ∈ {0, 1}^m` reject (`2 * failCount = 2^m`). -/
theorem quad_system_soundness (m : Nat) (lhs rhs : List Bool)
    (hl : lhs.length = m) (hr : rhs.length = m)
    (hfail : ∃ b ∈ vXor lhs rhs, b = true) :
    2 * countP (allVecs m) (fun c => dot c lhs != dot c rhs) = 2 ^ m := by
  have hd_len : (vXor lhs rhs).length = m := by
    have hlen : ∀ (a b : List Bool), a.length = b.length → (vXor a b).length = a.length := by
      intro a; induction a with
      | nil => intro b _; rfl
      | cons x xs ih =>
        intro b hab; cases b with
        | nil => simp at hab
        | cons y ys => simp only [List.length_cons] at hab ⊢; simp [vXor, ih ys (by omega)]
    rw [hlen lhs rhs (by omega), hl]
  have hcongr : countP (allVecs m) (fun c => dot c lhs != dot c rhs) =
      countP (allVecs m) (fun c => dot c (vXor lhs rhs)) := by
    apply countP_congr
    intro c _
    rw [dot_xor_right c lhs rhs (by omega)]
  rw [hcongr]
  exact dot_nonzero_half m (vXor lhs rhs) hd_len hfail

end ComplexityTheory.HadamardPCP

#print axioms ComplexityTheory.HadamardPCP.self_correct_soundness
#print axioms ComplexityTheory.HadamardPCP.outer_product_completeness
#print axioms ComplexityTheory.HadamardPCP.outer_product_soundness
#print axioms ComplexityTheory.HadamardPCP.quad_system_completeness
#print axioms ComplexityTheory.HadamardPCP.quad_system_soundness
