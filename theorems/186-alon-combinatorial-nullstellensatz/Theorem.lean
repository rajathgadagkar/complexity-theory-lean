/-!
# Theorem 186: Alon's Combinatorial Nullstellensatz (Non-Vanishing Theorem)

## Formalized Results
1. `univariate_nonvanishing`: A nonzero univariate integer polynomial `p` of degree `d`
   cannot vanish on a duplicate-free list `S` of more than `d` integers.
2. `alon_combinatorial_nullstellensatz`: If an `n`-variate integer polynomial `P` has total
   degree `≤ ∑_i d_i` and the coefficient of `∏_i x_i^{d_i}` is nonzero, then for any
   duplicate-free integer grids `S_i` with `|S_i| > d_i`, there exists a grid point
   `a ∈ ∏_i S_i` such that `P(a) ≠ 0`.
-/

namespace ComplexityTheory.AlonCombinatorialNullstellensatz

/-! ### Part 1: Univariate Integer Polynomials & Root Bound -/

/-- Univariate polynomial over `Int` as a list of coefficients `[c₀, c₁, ..., c_k]`
    representing `∑_j c_j X^j`. -/
abbrev UniPoly := List Int

/-- Evaluate a univariate polynomial at `a : Int` (Horner's rule). -/
def evalUni : UniPoly → Int → Int
  | [], _ => 0
  | c :: cs, a => c + a * evalUni cs a

/-- Polynomial addition. -/
def addUni : UniPoly → UniPoly → UniPoly
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => (c + d) :: addUni cs ds

/-- Multiply a univariate polynomial by `(X - a)`. -/
def mulLinear (a : Int) : UniPoly → UniPoly
  | [] => []
  | c :: cs => (-a * c) :: addUni [c] (mulLinear a cs)

/-- Quotient of dividing `p` by `(X - a)` (synthetic division):
    satisfies `evalUni p x = (x - a) * evalUni (divLinear a p) x + evalUni p a`. -/
def divLinear (a : Int) : UniPoly → UniPoly
  | [] => []
  | _ :: [] => []
  | _ :: cs => (evalUni cs a) :: divLinear a cs

theorem evalUni_divLinear (a : Int) (p : UniPoly) (x : Int) :
    evalUni p x = (x - a) * evalUni (divLinear a p) x + evalUni p a := by
  induction p with
  | nil => simp [evalUni, divLinear]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalUni, divLinear]
    | cons d ds =>
      change c + x * evalUni (d :: ds) x =
        (x - a) * (evalUni (d :: ds) a + x * evalUni (divLinear a (d :: ds)) x) +
          (c + a * evalUni (d :: ds) a)
      have h1 : x * evalUni (d :: ds) x =
          x * ((x - a) * evalUni (divLinear a (d :: ds)) x + evalUni (d :: ds) a) :=
        congrArg (x * ·) ih
      have h2 : (x - a) * (evalUni (d :: ds) a + x * evalUni (divLinear a (d :: ds)) x) =
          (x - a) * evalUni (d :: ds) a + x * ((x - a) * evalUni (divLinear a (d :: ds)) x) := by
        rw [Int.mul_add]
        have hcomm : (x - a) * (x * evalUni (divLinear a (d :: ds)) x) =
            x * ((x - a) * evalUni (divLinear a (d :: ds)) x) := by
          rw [← Int.mul_assoc, Int.mul_comm (x - a) x, Int.mul_assoc]
        rw [hcomm]
      have h3 : (x - a) * evalUni (d :: ds) a + a * evalUni (d :: ds) a = x * evalUni (d :: ds) a := by
        rw [Int.sub_mul]; omega
      rw [h1, Int.mul_add, h2]
      omega

theorem length_divLinear (a : Int) (p : UniPoly) :
    (divLinear a p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons _ cs ih =>
    cases cs with
    | nil => rfl
    | cons _ _ => simp only [divLinear, List.length_cons, ih]; omega

theorem getLast_divLinear (a : Int) :
    ∀ (p : UniPoly) (_h : p.length ≥ 2),
      (divLinear a p)[p.length - 2]'(by rw [length_divLinear]; omega) =
        p[p.length - 1]'(by omega) := by
  intro p
  induction p with
  | nil => intro h; simp at h
  | cons c cs ih =>
    cases cs with
    | nil => intro h; simp at h
    | cons d ds =>
      cases ds with
      | nil => intro _; simp [divLinear, evalUni]
      | cons e es =>
        intro _
        have hrec := ih (by simp)
        simp only [divLinear, List.length_cons] at hrec ⊢
        simpa using hrec

/-- **Theorem 186a (Univariate Non-Vanishing / Root Bound over `Int`)**:
    If `p` has length `d + 1` with nonzero leading coefficient `p[d] ≠ 0`,
    then on any duplicate-free list `S` of length `> d`, there exists `x ∈ S` with `evalUni p x ≠ 0`. -/
theorem univariate_nonvanishing :
    ∀ (d : Nat) (p : UniPoly) (_hp : p.length = d + 1) (_hlead : p[d]'(by omega) ≠ 0)
      (S : List Int) (_hnd : S.Nodup) (_hS : d < S.length),
      ∃ x ∈ S, evalUni p x ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro p hp hlead S _ hS
    cases p with
    | nil => simp at hp
    | cons c cs =>
      cases cs with
      | nil =>
        cases S with
        | nil => simp at hS
        | cons a _ =>
          refine ⟨a, List.mem_cons_self .., ?_⟩
          simpa [evalUni] using hlead
      | cons _ _ => simp at hp
  | succ d ih =>
    intro p hp hlead S hnd hS
    cases S with
    | nil => simp at hS
    | cons a rest =>
      by_cases ha : evalUni p a = 0
      · let q := divLinear a p
        have hqlen : q.length = d + 1 := by
          dsimp [q]; rw [length_divLinear, hp]; omega
        have hqlead : q[d]'(by omega) ≠ 0 := by
          have hlast := getLast_divLinear a p (by omega)
          have h1 : p.length - 2 = d := by omega
          have h2 : p.length - 1 = d + 1 := by omega
          have hEq : q[d]'(by omega) = p[d + 1]'(by omega) := by
            simpa [q, h1, h2] using hlast
          rw [hEq]
          exact hlead
        simp only [List.nodup_cons] at hnd
        have hrest_len : d < rest.length := by simp at hS; omega
        obtain ⟨x, hxrest, hqx⟩ := ih q hqlen hqlead rest hnd.2 hrest_len
        refine ⟨x, List.mem_cons_of_mem a hxrest, ?_⟩
        have hdiv := evalUni_divLinear a p x
        rw [ha, Int.add_zero] at hdiv
        rw [hdiv]
        intro hmul
        rcases Int.mul_eq_zero.mp hmul with hxa | hq0
        · have heq : x = a := by omega
          subst heq
          exact hnd.1 hxrest
        · exact hqx hq0
      · exact ⟨a, List.mem_cons_self .., ha⟩

/-! ### Part 2: Monic Vanishing Polynomial `∏_{s ∈ L} (X - s)` -/

private theorem evalUni_addUni (p q : UniPoly) (x : Int) :
    evalUni (addUni p q) x = evalUni p x + evalUni q x := by
  induction p generalizing q with
  | nil => simp [addUni, evalUni]
  | cons c cs ih =>
    cases q with
    | nil => simp [addUni, evalUni]
    | cons d ds =>
      simp only [addUni, evalUni, ih, Int.mul_add]
      omega

private theorem evalUni_mulLinear (a : Int) (p : UniPoly) (x : Int) :
    evalUni (mulLinear a p) x = (x - a) * evalUni p x := by
  induction p with
  | nil => simp [mulLinear, evalUni]
  | cons c cs ih =>
    simp only [mulLinear, evalUni, evalUni_addUni, ih, Int.mul_zero, Int.add_zero]
    have hcomm : x * ((x - a) * evalUni cs x) = (x - a) * (x * evalUni cs x) := by
      rw [← Int.mul_assoc, Int.mul_comm x (x - a), Int.mul_assoc]
    have hsub : (x - a) * c = x * c - a * c := Int.sub_mul x a c
    rw [Int.mul_add, Int.mul_add, hcomm, hsub, Int.neg_mul]
    omega

private theorem length_addUni_singleton (c : Int) (q : UniPoly) :
    (addUni [c] q).length = max 1 q.length := by
  cases q <;> simp [addUni]

private theorem length_mulLinear (a : Int) (p : UniPoly) (hp : p ≠ []) :
    (mulLinear a p).length = p.length + 1 := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil => simp [mulLinear, addUni]
    | cons d ds =>
      have hrec := ih (by simp)
      change ((-a * c) :: addUni [c] (mulLinear a (d :: ds))).length = (c :: d :: ds).length + 1
      rw [List.length_cons, length_addUni_singleton, hrec]
      simp only [List.length_cons]
      omega

private theorem getLast_mulLinear (a : Int) (p : UniPoly) (hp : p ≠ []) :
    (mulLinear a p)[p.length]'(by rw [length_mulLinear a p hp]; omega) =
      p[p.length - 1]'(by cases p with | nil => exact absurd rfl hp | cons _ _ => simp) := by
  induction p with
  | nil => exact absurd rfl hp
  | cons c cs ih =>
    cases cs with
    | nil => simp [mulLinear, addUni]
    | cons d ds =>
      have hrec := ih (by simp)
      have hne : mulLinear a (d :: ds) ≠ [] := by
        have hl := length_mulLinear a (d :: ds) (by simp)
        intro hempty; rw [hempty] at hl; simp at hl
      have hstep : (mulLinear a (c :: d :: ds))[(c :: d :: ds).length]'(by rw [length_mulLinear a _ hp]; omega) =
          (mulLinear a (d :: ds))[(d :: ds).length]'(by rw [length_mulLinear a _ (by simp)]; omega) := by
        have hadd_succ : ∀ (q : UniPoly) (k : Nat) (hk : k + 1 < q.length),
            (addUni [c] q)[k + 1]'(by rw [length_addUni_singleton]; omega) = q[k + 1]'hk := by
          intro q k hk; cases q with | nil => simp at hk | cons _ _ => rfl
        change ((-a * c) :: addUni [c] (mulLinear a (d :: ds)))[(d :: ds).length + 1]'(by
          have hl := length_mulLinear a (d :: ds) (by simp)
          simp only [List.length_cons, length_addUni_singleton, hl]; omega) = _
        rw [List.getElem_cons_succ]
        exact hadd_succ (mulLinear a (d :: ds)) ds.length (by rw [length_mulLinear a _ (by simp)]; simp)
      exact hstep.trans hrec

/-- Monic polynomial `∏_{s ∈ L} (X - s)` of degree `L.length`. -/
def monicGridPoly : List Int → UniPoly
  | [] => [1]
  | s :: rest => mulLinear s (monicGridPoly rest)

private theorem monicGridPoly_ne_nil (L : List Int) : monicGridPoly L ≠ [] := by
  induction L with
  | nil => simp [monicGridPoly]
  | cons s rest ih =>
    change mulLinear s (monicGridPoly rest) ≠ []
    cases hm : monicGridPoly rest with
    | nil => exact absurd hm ih
    | cons _ _ => simp [mulLinear]

private theorem monicGridPoly_length (L : List Int) : (monicGridPoly L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    change (mulLinear s (monicGridPoly rest)).length = (s :: rest).length + 1
    rw [length_mulLinear s _ (monicGridPoly_ne_nil rest), ih, List.length_cons]

private theorem monicGridPoly_lead (L : List Int) :
    (monicGridPoly L)[L.length]'(by rw [monicGridPoly_length]; omega) = 1 := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    have hlast := getLast_mulLinear s (monicGridPoly rest) (monicGridPoly_ne_nil rest)
    have hlen := monicGridPoly_length rest
    have h1 : (monicGridPoly (s :: rest))[(s :: rest).length]'(by rw [monicGridPoly_length]; omega) =
        (mulLinear s (monicGridPoly rest))[(monicGridPoly rest).length]'(by
          rw [length_mulLinear s _ (monicGridPoly_ne_nil rest)]; omega) := by
      congr 1; simp [hlen]
    have h2 : (monicGridPoly rest)[(monicGridPoly rest).length - 1]'(by rw [hlen]; omega) =
        (monicGridPoly rest)[rest.length]'(by rw [hlen]; omega) := by
      congr 1; omega
    exact h1.trans (hlast.trans (h2.trans ih))

private theorem evalUni_monicGridPoly_eq_zero (L : List Int) :
    ∀ x ∈ L, evalUni (monicGridPoly L) x = 0 := by
  induction L with
  | nil => intro x hx; simp at hx
  | cons s rest ih =>
    intro x hx
    simp only [monicGridPoly, evalUni_mulLinear]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hrest
    · simp
    · rw [ih x hrest, Int.mul_zero]

/-! ### Part 3: Multivariate Polynomials & Grid Reduction -/

/-- Recursive `n`-variate polynomials over `Int`:
    `MvPoly 0 = Int`, `MvPoly (n + 1) = List (MvPoly n)` (coefficients in `x_n`). -/
abbrev MvPoly : Nat → Type
  | 0 => Int
  | n + 1 => List (MvPoly n)

/-- Zero `n`-variate polynomial. -/
def zeroMv : (n : Nat) → MvPoly n
  | 0 => (0 : Int)
  | _ + 1 => []

/-- Pointwise list addition parameterized by an elementwise addition function. -/
def addList {α : Type} (f : α → α → α) : List α → List α → List α
  | [], q => q
  | p, [] => p
  | c :: cs, d :: ds => f c d :: addList f cs ds

/-- Addition of `n`-variate polynomials. -/
def addMv : {n : Nat} → MvPoly n → MvPoly n → MvPoly n
  | 0, a, b => a + b
  | n + 1, ps, qs => addList (addMv (n := n)) ps qs

/-- Scalar multiplication of an `n`-variate polynomial by `c : Int`. -/
def smulMv : {n : Nat} → Int → MvPoly n → MvPoly n
  | 0, c, a => c * a
  | n + 1, c, ps => ps.map (smulMv (n := n) c)

/-- Evaluate an `n`-variate polynomial at `a : Fin n → Int`. -/
def evalMv : {n : Nat} → MvPoly n → (Fin n → Int) → Int
  | 0, c, _ => c
  | n + 1, ps, a =>
      evalUni (ps.map (fun q => evalMv q (fun i => a ⟨i.val, by omega⟩))) (a ⟨n, Nat.lt_succ_self n⟩)

/-- Coefficient of monomial `∏_{i=0}^{n-1} x_i^{e i}` in `P : MvPoly n`. -/
def coeffMv : {n : Nat} → MvPoly n → (Fin n → Nat) → Int
  | 0, c, _ => c
  | n + 1, ps, e =>
      let k := e ⟨n, Nat.lt_succ_self n⟩
      if hk : k < ps.length then
        coeffMv (ps[k]'hk) (fun i => e ⟨i.val, by omega⟩)
      else 0

/-- Sum of degree tuple `d : Fin n → Nat`. -/
def sumDeg : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, d => sumDeg (fun i : Fin n => d ⟨i.val, by omega⟩) + d ⟨n, Nat.lt_succ_self n⟩

/-- Total-degree bound: `ps.length ≤ D + 1` and each `ps[k]` has total degree `≤ D - k`. -/
def TotalDegLe : {n : Nat} → MvPoly n → Nat → Prop
  | 0, _, _ => True
  | _ + 1, ps, D =>
      ps.length ≤ D + 1 ∧ ∀ (k : Nat) (hk : k < ps.length), TotalDegLe (ps[k]'hk) (D - k)

private theorem evalMv_zero (n : Nat) (a : Fin n → Int) : evalMv (zeroMv n) a = 0 := by
  cases n <;> rfl

private theorem totalDegLe_zero (n D : Nat) : TotalDegLe (zeroMv n) D := by
  cases n with
  | zero => trivial
  | succ _ => exact ⟨Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

private theorem totalDegLe_mono : ∀ {n : Nat} (P : MvPoly n) {D₁ D₂ : Nat},
    D₁ ≤ D₂ → TotalDegLe P D₁ → TotalDegLe P D₂ := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ _ ih =>
    intro ps D₁ D₂ hle ⟨hlen, hcoeff⟩
    refine ⟨by omega, fun k hk => ih (ps[k]'hk) (by omega) (hcoeff k hk)⟩

private theorem coeffMv_eq_zero_of_totalDegLe_lt :
    ∀ {n : Nat} (P : MvPoly n) (D : Nat) (e : Fin n → Nat),
      TotalDegLe P D → D < sumDeg e → coeffMv P e = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hlt; simp [sumDeg] at hlt
  | succ n ih =>
    intro ps D e ⟨_, hdeg⟩ hlt
    simp only [coeffMv]
    split
    · rename_i hk
      have hsub : D - e ⟨n, Nat.lt_succ_self n⟩ < sumDeg (fun i : Fin n => e ⟨i.val, by omega⟩) := by
        simp only [sumDeg] at hlt; omega
      exact ih (ps[e ⟨n, Nat.lt_succ_self n⟩]'hk) (D - e ⟨n, Nat.lt_succ_self n⟩)
        (fun i => e ⟨i.val, by omega⟩) (hdeg _ hk) hsub
    · rfl

private theorem evalMv_addMv : ∀ {n : Nat} (P Q : MvPoly n) (a : Fin n → Int),
    evalMv (addMv P Q) a = evalMv P a + evalMv Q a := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro ps qs a
    induction ps generalizing qs with
    | nil => simp [addMv, addList, evalMv, evalUni]
    | cons c cs ihc =>
      cases qs with
      | nil => simp [addMv, addList, evalMv, evalUni]
      | cons d ds =>
        simp only [addMv, addList, evalMv, List.map_cons, evalUni] at ihc ⊢
        rw [ih c d _, ihc ds, Int.mul_add]
        omega

private theorem evalMv_smulMv : ∀ {n : Nat} (c : Int) (P : MvPoly n) (a : Fin n → Int),
    evalMv (smulMv c P) a = c * evalMv P a := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro c ps a
    induction ps with
    | nil => simp [smulMv, evalMv, evalUni]
    | cons p rest ihr =>
      simp only [smulMv, List.map_cons, evalMv, evalUni] at ihr ⊢
      rw [ih c p _, ihr, Int.mul_add]
      have hcomm : a ⟨n, Nat.lt_succ_self n⟩ *
          (c * evalUni (rest.map (fun q => evalMv q (fun i => a ⟨i.val, by omega⟩))) (a ⟨n, Nat.lt_succ_self n⟩)) =
          c * (a ⟨n, Nat.lt_succ_self n⟩ *
            evalUni (rest.map (fun q => evalMv q (fun i => a ⟨i.val, by omega⟩))) (a ⟨n, Nat.lt_succ_self n⟩)) := by
        rw [← Int.mul_assoc, Int.mul_comm (a ⟨n, Nat.lt_succ_self n⟩) c, Int.mul_assoc]
      rw [hcomm]

private theorem coeffMv_addMv : ∀ {n : Nat} (P Q : MvPoly n) (e : Fin n → Nat),
    coeffMv (addMv P Q) e = coeffMv P e + coeffMv Q e := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro ps qs e
    have hidx : ∀ (ps qs : List (MvPoly n)) (k : Nat) (e' : Fin n → Nat),
        (if hk : k < (addList (addMv (n := n)) ps qs).length then
          coeffMv ((addList (addMv (n := n)) ps qs)[k]'hk) e' else 0) =
        (if hk : k < ps.length then coeffMv (ps[k]'hk) e' else 0) +
        (if hk : k < qs.length then coeffMv (qs[k]'hk) e' else 0) := by
      intro ps
      induction ps with
      | nil => intro qs k e'; simp [addList, Int.zero_add]; rfl
      | cons c cs ihc =>
        intro qs k e'
        cases qs with
        | nil => simp [addList, Int.add_zero]; rfl
        | cons d ds =>
          cases k with
          | zero => simp [addList, ih]
          | succ k' =>
            have hrec := ihc ds k' e'
            change (if hk : k' + 1 < (addMv c d :: addList (addMv (n := n)) cs ds).length then
              coeffMv ((addMv c d :: addList (addMv (n := n)) cs ds)[k' + 1]'hk) e' else 0) =
              (if hk : k' + 1 < (c :: cs).length then coeffMv ((c :: cs)[k' + 1]'hk) e' else 0) +
              (if hk : k' + 1 < (d :: ds).length then coeffMv ((d :: ds)[k' + 1]'hk) e' else 0)
            split <;> split <;> split <;> rename_i h1 h2 h3
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show k' < (addList (addMv (n := n)) cs ds).length by omega,
                show k' < cs.length by omega, show k' < ds.length by omega, dite_true] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show k' < (addList (addMv (n := n)) cs ds).length by omega,
                show k' < cs.length by omega, show ¬(k' < ds.length) by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show k' < (addList (addMv (n := n)) cs ds).length by omega,
                show ¬(k' < cs.length) by omega, show k' < ds.length by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show k' < (addList (addMv (n := n)) cs ds).length by omega,
                show ¬(k' < cs.length) by omega, show ¬(k' < ds.length) by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show ¬(k' < (addList (addMv (n := n)) cs ds).length) by omega,
                show k' < cs.length by omega, show k' < ds.length by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show ¬(k' < (addList (addMv (n := n)) cs ds).length) by omega,
                show k' < cs.length by omega, show ¬(k' < ds.length) by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [List.getElem_cons_succ]
              simp only [show ¬(k' < (addList (addMv (n := n)) cs ds).length) by omega,
                show ¬(k' < cs.length) by omega, show k' < ds.length by omega, dite_true, dite_false] at hrec
              exact hrec
            · simp only [List.length_cons] at h1 h2 h3
              simp only [show ¬(k' < (addList (addMv (n := n)) cs ds).length) by omega,
                show ¬(k' < cs.length) by omega, show ¬(k' < ds.length) by omega, dite_false] at hrec
              exact hrec
    exact hidx ps qs (e ⟨n, Nat.lt_succ_self n⟩) (fun i => e ⟨i.val, by omega⟩)

private theorem length_addList_le {α : Type} (f : α → α → α) (p q : List α) :
    (addList f p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addList]
  | cons c cs ih =>
    cases q with
    | nil => simp [addList]
    | cons d ds => simp only [addList, List.length_cons]; have := ih ds; omega

private theorem totalDegLe_addMv : ∀ {n : Nat} (P Q : MvPoly n) (D : Nat),
    TotalDegLe P D → TotalDegLe Q D → TotalDegLe (addMv P Q) D := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; trivial
  | succ n ih =>
    intro ps qs D hP hQ
    have hlen := length_addList_le (addMv (n := n)) ps qs
    refine ⟨by change (addList (addMv (n := n)) ps qs).length ≤ D + 1; have := hP.1; have := hQ.1; omega, ?_⟩
    have hrec : ∀ (ps qs : List (MvPoly n)) (k : Nat) (hk : k < (addList (addMv (n := n)) ps qs).length) (D' : Nat),
        (∀ j (hj : j < ps.length), TotalDegLe (ps[j]'hj) (D' - j)) →
        (∀ j (hj : j < qs.length), TotalDegLe (qs[j]'hj) (D' - j)) →
        TotalDegLe ((addList (addMv (n := n)) ps qs)[k]'hk) (D' - k) := by
      intro ps
      induction ps with
      | nil => intro qs k hk D' _ hQ'; exact hQ' k hk
      | cons c cs ihc =>
        intro qs k hk D' hP' hQ'
        cases qs with
        | nil => exact hP' k hk
        | cons d ds =>
          cases k with
          | zero =>
            simp only [addList, List.getElem_cons_zero, Nat.sub_zero]
            have hc : TotalDegLe c D' := hP' 0 (Nat.zero_lt_succ _)
            have hd : TotalDegLe d D' := hQ' 0 (Nat.zero_lt_succ _)
            exact ih c d D' hc hd
          | succ k' =>
            simp only [addList, List.getElem_cons_succ]
            have h1 : ∀ j (hj : j < cs.length), TotalDegLe (cs[j]'hj) ((D' - 1) - j) := by
              intro j hj
              have := hP' (j + 1) (by simp; omega)
              have hsub : D' - (j + 1) = (D' - 1) - j := by omega
              simpa [hsub] using this
            have h2 : ∀ j (hj : j < ds.length), TotalDegLe (ds[j]'hj) ((D' - 1) - j) := by
              intro j hj
              have := hQ' (j + 1) (by simp; omega)
              have hsub : D' - (j + 1) = (D' - 1) - j := by omega
              simpa [hsub] using this
            have hsub : D' - (k' + 1) = (D' - 1) - k' := by omega
            rw [hsub]
            exact ihc ds k' (by simpa [addList] using hk) (D' - 1) h1 h2
    intro k hk
    exact hrec ps qs k hk D hP.2 hQ.2

private theorem totalDegLe_smulMv : ∀ {n : Nat} (c : Int) (P : MvPoly n) (D : Nat),
    TotalDegLe P D → TotalDegLe (smulMv c P) D := by
  intro n
  induction n with
  | zero => intro _ _ _ _; trivial
  | succ n ih =>
    intro c ps D ⟨hlen, hdeg⟩
    refine ⟨by simpa [smulMv] using hlen, fun k hk => ?_⟩
    simp only [smulMv, List.getElem_map]
    exact ih c (ps[k]'(by simpa [smulMv] using hk)) (D - k) (hdeg k _)

/-- Build the polynomial `q * X^shift * g(X)` in `MvPoly (n + 1)`. -/
def mulShiftUni {n : Nat} (shift : Nat) (q : MvPoly n) (g : UniPoly) : MvPoly (n + 1) :=
  List.replicate shift (zeroMv n) ++ g.map (fun c => smulMv c q)

private theorem evalMv_mulShiftUni {n : Nat} (shift : Nat) (q : MvPoly n) (g : UniPoly)
    (a : Fin (n + 1) → Int) :
    evalMv (mulShiftUni shift q g) a =
      (a ⟨n, Nat.lt_succ_self n⟩) ^ shift * evalMv q (fun i => a ⟨i.val, by omega⟩) *
        evalUni g (a ⟨n, Nat.lt_succ_self n⟩) := by
  unfold mulShiftUni
  induction shift with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Int.pow_zero, Int.one_mul]
    induction g with
    | nil => simp [evalMv, evalUni]
    | cons c cs ih =>
      simp only [List.map_cons, evalMv, evalUni] at ih ⊢
      rw [evalMv_smulMv, ih, Int.mul_add]
      have h1 : c * evalMv q (fun i => a ⟨i.val, by omega⟩) =
          evalMv q (fun i => a ⟨i.val, by omega⟩) * c := Int.mul_comm _ _
      have h2 : a ⟨n, Nat.lt_succ_self n⟩ *
          (evalMv q (fun i => a ⟨i.val, by omega⟩) * evalUni cs (a ⟨n, Nat.lt_succ_self n⟩)) =
          evalMv q (fun i => a ⟨i.val, by omega⟩) *
          (a ⟨n, Nat.lt_succ_self n⟩ * evalUni cs (a ⟨n, Nat.lt_succ_self n⟩)) := by
        rw [← Int.mul_assoc, Int.mul_comm (a ⟨n, Nat.lt_succ_self n⟩) _, Int.mul_assoc]
      rw [h1, h2]
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, evalMv, List.map_cons, evalUni,
      evalMv_zero, Int.zero_add] at ih ⊢
    rw [ih, Int.pow_succ]
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a ⟨n, Nat.lt_succ_self n⟩) _]

private theorem totalDegLe_mulShiftUni {n : Nat} (shift : Nat) (q : MvPoly n) (g : UniPoly)
    (D Dq : Nat) (hq : TotalDegLe q Dq) (hD : shift + g.length ≤ D + 1)
    (hDq : ∀ j, j < g.length → Dq ≤ D - (shift + j)) :
    TotalDegLe (mulShiftUni shift q g) D := by
  unfold mulShiftUni
  refine ⟨by simp; omega, fun k hk => ?_⟩
  by_cases hks : k < shift
  · have hget : (List.replicate shift (zeroMv n) ++ g.map (fun c => smulMv c q))[k]'hk = zeroMv n := by
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [hget]
    exact totalDegLe_zero n (D - k)
  · have hk_sub : k - shift < g.length := by simp at hk; omega
    have hget : (List.replicate shift (zeroMv n) ++ g.map (fun c => smulMv c q))[k]'hk =
        smulMv (g[k - shift]'hk_sub) q := by
      rw [List.getElem_append_right (by simp; omega)]
      simp
    rw [hget]
    have hle : Dq ≤ D - k := by
      have := hDq (k - shift) hk_sub
      have heq : shift + (k - shift) = k := by omega
      rwa [heq] at this
    exact totalDegLe_smulMv _ q (D - k) (totalDegLe_mono q hle hq)

/-- One reduction step on `ps : MvPoly (n + 1)` modulo a monic `g : UniPoly` of length `m + 1`:
    when `ps.length > m`, replaces the top term `ps[L - 1] * X^{L - 1}` with
    `-ps[L - 1] * X^{L - 1 - m} * (g.take m)`. -/
def reduceStep {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1)) : MvPoly (n + 1) :=
  if _h : m < ps.length then
    let L := ps.length - 1
    let q := ps[L]'(by omega)
    let low := ps.take L
    let corr := mulShiftUni (L - m) (smulMv (-1) q) (g.take m)
    addMv (n := n + 1) low corr
  else ps

private theorem evalUni_take_of_monic (g : UniPoly) (m : Nat) (hlen : g.length = m + 1)
    (hlead : g[m]'(by omega) = 1) (x : Int) :
    evalUni g x = evalUni (g.take m) x + x ^ m := by
  induction g generalizing m with
  | nil => simp at hlen
  | cons c cs ih =>
    cases m with
    | zero =>
      cases cs with
      | nil =>
        simp only [List.getElem_cons_zero] at hlead
        simp [evalUni, hlead]
      | cons _ _ => simp at hlen
    | succ m' =>
      simp only [List.length_cons] at hlen
      simp only [List.getElem_cons_succ] at hlead
      have hrec := ih m' (by omega) hlead
      simp only [List.take_succ_cons, evalUni, hrec, Int.mul_add, Int.pow_succ]
      rw [Int.mul_comm (x ^ m') x]
      omega

private theorem evalMv_take_top {n : Nat} (ps : MvPoly (n + 1)) (hpos : 0 < ps.length)
    (a : Fin (n + 1) → Int) :
    evalMv ps a =
      evalMv (ps.take (ps.length - 1)) a +
        (a ⟨n, Nat.lt_succ_self n⟩) ^ (ps.length - 1) *
          evalMv (ps[ps.length - 1]'(by omega)) (fun i => a ⟨i.val, by omega⟩) := by
  induction ps with
  | nil => simp at hpos
  | cons p rest ih =>
    cases rest with
    | nil => simp [evalMv, evalUni]
    | cons r rs =>
      have hrec := ih (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons, evalMv, List.map_cons,
        evalUni, List.getElem_cons_succ] at hrec ⊢
      have hcomm : a ⟨n, Nat.lt_succ_self n⟩ *
          ((a ⟨n, Nat.lt_succ_self n⟩) ^ rs.length * evalMv (r :: rs)[rs.length] (fun i => a ⟨i.val, by omega⟩)) =
          (a ⟨n, Nat.lt_succ_self n⟩) ^ (rs.length + 1) * evalMv (r :: rs)[rs.length] (fun i => a ⟨i.val, by omega⟩) := by
        rw [← Int.mul_assoc, Int.pow_succ, Int.mul_comm ((a ⟨n, Nat.lt_succ_self n⟩) ^ rs.length) _]
      rw [hrec, Int.mul_add, hcomm]
      omega

private theorem length_reduceStep_lt {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1))
    (hm : m < ps.length) :
    (reduceStep g m ps).length < ps.length := by
  unfold reduceStep
  simp only [hm, dite_true]
  have hlen := length_addList_le (addMv (n := n)) (ps.take (ps.length - 1))
    (mulShiftUni (ps.length - 1 - m) (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take m))
  have h1 : (ps.take (ps.length - 1)).length ≤ ps.length - 1 := by simp
  have h2 : (mulShiftUni (ps.length - 1 - m) (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take m)).length ≤
      ps.length - 1 := by
    simp [mulShiftUni]; omega
  change (addList (addMv (n := n)) (ps.take (ps.length - 1))
    (mulShiftUni (ps.length - 1 - m) (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take m))).length < ps.length
  omega

private theorem evalMv_reduceStep {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1))
    (hlen : g.length = m + 1) (hlead : g[m]'(by omega) = 1)
    (a : Fin (n + 1) → Int) (hroot : evalUni g (a ⟨n, Nat.lt_succ_self n⟩) = 0) :
    evalMv (reduceStep g m ps) a = evalMv ps a := by
  unfold reduceStep
  split
  · rename_i hm
    rw [evalMv_addMv, evalMv_mulShiftUni, evalMv_smulMv]
    have htop := evalMv_take_top ps (by omega) a
    have hg := evalUni_take_of_monic g m hlen hlead (a ⟨n, Nat.lt_succ_self n⟩)
    rw [hroot] at hg
    have hgtake : evalUni (g.take m) (a ⟨n, Nat.lt_succ_self n⟩) = -((a ⟨n, Nat.lt_succ_self n⟩) ^ m) := by
      omega
    rw [hgtake, htop]
    have hpow : (a ⟨n, Nat.lt_succ_self n⟩) ^ (ps.length - 1 - m) *
        (-1 * evalMv (ps[ps.length - 1]'(by omega)) (fun i => a ⟨i.val, by omega⟩)) *
        -((a ⟨n, Nat.lt_succ_self n⟩) ^ m) =
        (a ⟨n, Nat.lt_succ_self n⟩) ^ (ps.length - 1) *
          evalMv (ps[ps.length - 1]'(by omega)) (fun i => a ⟨i.val, by omega⟩) := by
      have hexp : (ps.length - 1 - m) + m = ps.length - 1 := by omega
      have hpm : (a ⟨n, Nat.lt_succ_self n⟩) ^ (ps.length - 1 - m) * (a ⟨n, Nat.lt_succ_self n⟩) ^ m =
          (a ⟨n, Nat.lt_succ_self n⟩) ^ (ps.length - 1) := by
        rw [← Int.pow_add, hexp]
      rw [Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
      rw [Int.mul_assoc, Int.mul_comm (evalMv _ _) _, ← Int.mul_assoc, hpm]
    rw [hpow]
  · rfl

private theorem totalDegLe_reduceStep {n : Nat} (g : UniPoly) (m D : Nat) (ps : MvPoly (n + 1))
    (hdeg : TotalDegLe ps D) :
    TotalDegLe (reduceStep g m ps) D := by
  unfold reduceStep
  split
  · rename_i hm
    have hlow : TotalDegLe (n := n + 1) (ps.take (ps.length - 1)) D := by
      refine ⟨by have := hdeg.1; simp; omega, fun k hk => ?_⟩
      simp only [List.getElem_take]
      exact hdeg.2 k (by simp at hk; omega)
    have hq : TotalDegLe (smulMv (-1) (ps[ps.length - 1]'(by omega))) (D - (ps.length - 1)) :=
      totalDegLe_smulMv (-1) _ _ (hdeg.2 (ps.length - 1) (by omega))
    have hcorr : TotalDegLe (n := n + 1)
        (mulShiftUni (ps.length - 1 - m) (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take m)) D := by
      apply totalDegLe_mulShiftUni _ _ _ D (D - (ps.length - 1)) hq
      · have := hdeg.1; simp; omega
      · intro j hj; simp at hj; omega
    exact totalDegLe_addMv (n := n + 1) _ _ D hlow hcorr
  · exact hdeg

private theorem coeffMv_reduceStep {n : Nat} (g : UniPoly) (d : Fin (n + 1) → Nat)
    (ps : MvPoly (n + 1)) (hdeg : TotalDegLe ps (sumDeg d)) :
    coeffMv (reduceStep g (d ⟨n, Nat.lt_succ_self n⟩ + 1) ps) d = coeffMv ps d := by
  let dn := d ⟨n, Nat.lt_succ_self n⟩
  unfold reduceStep
  split
  · rename_i hm
    rw [coeffMv_addMv]
    have hlow : coeffMv (n := n + 1) (ps.take (ps.length - 1)) d = coeffMv ps d := by
      simp only [coeffMv]
      have h1 : d ⟨n, Nat.lt_succ_self n⟩ < ps.length - 1 := by omega
      have h2 : d ⟨n, Nat.lt_succ_self n⟩ < ps.length := by omega
      simp [h1, h2]
    have hcorr_deg : TotalDegLe (n := n + 1)
        (mulShiftUni (ps.length - 1 - (dn + 1))
          (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take (dn + 1))) (sumDeg d - 1) := by
      have hq : TotalDegLe (smulMv (-1) (ps[ps.length - 1]'(by omega))) (sumDeg d - (ps.length - 1)) :=
        totalDegLe_smulMv (-1) _ _ (hdeg.2 (ps.length - 1) (by omega))
      apply totalDegLe_mulShiftUni _ _ _ (sumDeg d - 1) (sumDeg d - (ps.length - 1)) hq
      · have := hdeg.1; simp; omega
      · intro j hj; simp at hj; omega
    have hcorr_zero : coeffMv (n := n + 1)
        (mulShiftUni (ps.length - 1 - (dn + 1))
          (smulMv (-1) (ps[ps.length - 1]'(by omega))) (g.take (dn + 1))) d = 0 := by
      apply coeffMv_eq_zero_of_totalDegLe_lt _ (sumDeg d - 1) d hcorr_deg
      have hpos : 0 < sumDeg d := by
        have := hdeg.1
        omega
      omega
    rw [hlow, hcorr_zero, Int.add_zero]
  · rfl

/-- Repeatedly reduce `ps : MvPoly (n + 1)` modulo `g` until `ps.length ≤ m`. -/
def reduceTop {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1)) : MvPoly (n + 1) :=
  if h : m < ps.length then
    have : (reduceStep g m ps).length < ps.length := length_reduceStep_lt g m ps h
    reduceTop g m (reduceStep g m ps)
  else ps
termination_by ps.length

private theorem reduceTop_length_le {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1)) :
    (reduceTop g m ps).length ≤ m := by
  unfold reduceTop
  split
  · rename_i h
    have : (reduceStep g m ps).length < ps.length := length_reduceStep_lt g m ps h
    exact reduceTop_length_le g m (reduceStep g m ps)
  · omega
termination_by ps.length

private theorem evalMv_reduceTop {n : Nat} (g : UniPoly) (m : Nat) (ps : MvPoly (n + 1))
    (hlen : g.length = m + 1) (hlead : g[m]'(by omega) = 1)
    (a : Fin (n + 1) → Int) (hroot : evalUni g (a ⟨n, Nat.lt_succ_self n⟩) = 0) :
    evalMv (reduceTop g m ps) a = evalMv ps a := by
  unfold reduceTop
  split
  · rename_i h
    have : (reduceStep g m ps).length < ps.length := length_reduceStep_lt g m ps h
    rw [evalMv_reduceTop g m (reduceStep g m ps) hlen hlead a hroot]
    exact evalMv_reduceStep g m ps hlen hlead a hroot
  · rfl
termination_by ps.length

private theorem totalDegLe_reduceTop {n : Nat} (g : UniPoly) (m D : Nat) (ps : MvPoly (n + 1))
    (hdeg : TotalDegLe ps D) :
    TotalDegLe (reduceTop g m ps) D := by
  unfold reduceTop
  split
  · rename_i h
    have : (reduceStep g m ps).length < ps.length := length_reduceStep_lt g m ps h
    exact totalDegLe_reduceTop g m D (reduceStep g m ps) (totalDegLe_reduceStep g m D ps hdeg)
  · exact hdeg
termination_by ps.length

private theorem coeffMv_reduceTop {n : Nat} (g : UniPoly) (d : Fin (n + 1) → Nat)
    (ps : MvPoly (n + 1)) (hdeg : TotalDegLe ps (sumDeg d)) :
    coeffMv (reduceTop g (d ⟨n, Nat.lt_succ_self n⟩ + 1) ps) d = coeffMv ps d := by
  unfold reduceTop
  split
  · rename_i h
    have : (reduceStep g (d ⟨n, Nat.lt_succ_self n⟩ + 1) ps).length < ps.length :=
      length_reduceStep_lt g _ ps h
    rw [coeffMv_reduceTop g d (reduceStep g _ ps) (totalDegLe_reduceStep g _ _ ps hdeg)]
    exact coeffMv_reduceStep g d ps hdeg
  · rfl
termination_by ps.length

/-! ### Part 4: Alon's Combinatorial Nullstellensatz (Theorem 1.2, 1999) -/

/-- **Theorem 186b (Alon's Combinatorial Nullstellensatz — Non-Vanishing Theorem, 1999)**:
    Let `P : MvPoly n` have total degree `≤ ∑_i d_i` (`TotalDegLe P (sumDeg d)`) and
    nonzero coefficient `coeffMv P d ≠ 0` of `∏_i x_i^{d_i}`.
    Then for any duplicate-free integer sets `S : Fin n → List Int` with `d i < (S i).length`,
    there exists a grid point `a : Fin n → Int` with `∀ i, a i ∈ S i` and `evalMv P a ≠ 0`. -/
theorem alon_combinatorial_nullstellensatz :
    ∀ {n : Nat} (P : MvPoly n) (d : Fin n → Nat)
      (_hdeg : TotalDegLe P (sumDeg d))
      (_hcoeff : coeffMv P d ≠ 0)
      (S : Fin n → List Int)
      (_hnd : ∀ i, (S i).Nodup)
      (_hS : ∀ i, d i < (S i).length),
      ∃ a : Fin n → Int, (∀ i, a i ∈ S i) ∧ evalMv P a ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcoeff _ _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, hcoeff⟩
  | succ n ih =>
    intro P d hdeg hcoeff S hnd hS
    let d' : Fin n → Nat := fun i => d ⟨i.val, by omega⟩
    let dn : Nat := d ⟨n, Nat.lt_succ_self n⟩
    let Sn : List Int := (S ⟨n, Nat.lt_succ_self n⟩).take (dn + 1)
    have hSn_len : Sn.length = dn + 1 := by
      have := hS ⟨n, Nat.lt_succ_self n⟩
      simp [Sn]; omega
    have hSn_nd : Sn.Nodup := (hnd ⟨n, Nat.lt_succ_self n⟩).take
    have hSn_sub : ∀ x ∈ Sn, x ∈ S ⟨n, Nat.lt_succ_self n⟩ := fun x hx => List.mem_of_mem_take hx
    let g := monicGridPoly Sn
    have hg_len : g.length = (dn + 1) + 1 := by
      rw [monicGridPoly_length, hSn_len]
    have hg_lead : g[dn + 1]'(by omega) = 1 := by
      have := monicGridPoly_lead Sn
      simpa [g, hSn_len] using this
    let P' := reduceTop g (dn + 1) P
    have hP'_len_le : P'.length ≤ dn + 1 := reduceTop_length_le g (dn + 1) P
    have hP'_deg : TotalDegLe P' (sumDeg d) := totalDegLe_reduceTop g (dn + 1) (sumDeg d) P hdeg
    have hP'_coeff : coeffMv P' d ≠ 0 := by
      rw [coeffMv_reduceTop g d P hdeg]; exact hcoeff
    have hdn_lt : dn < P'.length := by
      by_cases hlt : dn < P'.length
      · exact hlt
      · exfalso
        simp only [coeffMv, dn, hlt, dite_false] at hP'_coeff
        exact hP'_coeff rfl
    have hP'_len : P'.length = dn + 1 := by omega
    let Q : MvPoly n := P'[dn]'hdn_lt
    have hQ_coeff : coeffMv Q d' ≠ 0 := by
      simpa [coeffMv, Q, d', dn, hdn_lt] using hP'_coeff
    have hQ_deg : TotalDegLe Q (sumDeg d') := by
      have h := hP'_deg.2 dn hdn_lt
      have hsub : sumDeg d - dn = sumDeg d' := by
        change (sumDeg d' + dn) - dn = sumDeg d'
        omega
      simpa [Q, hsub] using h
    obtain ⟨a', ha'_mem, hQa'⟩ := ih Q d' hQ_deg hQ_coeff
      (fun i => S ⟨i.val, by omega⟩) (fun i => hnd _) (fun i => hS _)
    let R : UniPoly := P'.map (fun q => evalMv q a')
    have hR_len : R.length = dn + 1 := by simp [R, hP'_len]
    have hR_lead : R[dn]'(by omega) ≠ 0 := by
      simpa [R, Q] using hQa'
    obtain ⟨an, han_Sn, hRan⟩ := univariate_nonvanishing dn R hR_len hR_lead Sn hSn_nd (by omega)
    let a : Fin (n + 1) → Int := fun i =>
      if h : i.val < n then a' ⟨i.val, h⟩ else an
    refine ⟨a, ?_, ?_⟩
    · intro i
      dsimp [a]
      split
      · rename_i h
        exact ha'_mem ⟨i.val, h⟩
      · rename_i h
        have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
        rw [hi]
        exact hSn_sub an han_Sn
    · have ha_last : a ⟨n, Nat.lt_succ_self n⟩ = an := by simp [a]
      have ha_init : (fun i : Fin n => a ⟨i.val, by omega⟩) = a' := by
        funext i; simp [a, i.isLt]
      have hroot : evalUni g (a ⟨n, Nat.lt_succ_self n⟩) = 0 := by
        rw [ha_last]
        exact evalUni_monicGridPoly_eq_zero Sn an han_Sn
      have heq : evalMv P' a = evalMv P a :=
        evalMv_reduceTop g (dn + 1) P hg_len hg_lead a hroot
      rw [← heq]
      simpa [evalMv, R, ha_init, ha_last] using hRan

#print axioms univariate_nonvanishing
#print axioms alon_combinatorial_nullstellensatz

end ComplexityTheory.AlonCombinatorialNullstellensatz
