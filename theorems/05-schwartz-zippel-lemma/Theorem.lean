/-!
# Theorem 5: The Schwartz–Zippel Lemma (Polynomial Identity Testing)

This file formalizes the Schwartz–Zippel Lemma (DeMillo–Lipton 1978,
Zippel 1979, Schwartz 1980) over the integers `ℤ`:
1. Univariate polynomial evaluation via Horner's rule (`eval₁`), Ruffini synthetic
   division by `(x - r)` (`ruffini`), and the Univariate Root Bound
   (`univariate_root_bound`): a nonzero polynomial of degree `≤ d` over `ℤ`
   has at most `d` roots in any duplicate-free finite set `S ⊆ ℤ`.
2. Recursive multivariate polynomials `MPoly n` over `ℤ`, evaluation (`eval`),
   total degree bound (`DegLe`), and nonzeroness (`IsNonzero`).
3. **Schwartz–Zippel Lemma** (`schwartz_zippel`):
   For every nonzero `n`-variable polynomial `P : MPoly n` (`n ≥ 1`) of total
   degree `≤ d` and every duplicate-free finite set `S : List Int`, the number
   of roots of `P` in `S^n` is at most `d * S.length ^ (n - 1)`, i.e.,
   `Pr_{r ∈ S^n}[P(r) = 0] ≤ d / |S|`.

Zero external dependencies; verified in pure Lean 4.
-/

namespace ComplexityTheory.SchwartzZippel

/-! ### Part 1: Univariate Polynomials over `ℤ` and the Root Bound -/

/-- Evaluate univariate polynomial `P = [a₀, a₁, ..., a_k]` at `x : Int` via Horner's rule. -/
def eval₁ : List Int → Int → Int
  | [], _ => 0
  | a :: ps, x => a + x * eval₁ ps x

/-- A univariate polynomial is nonzero if some coefficient is nonzero. -/
def IsNonzero₁ : List Int → Prop
  | [] => False
  | a :: ps => a ≠ 0 ∨ IsNonzero₁ ps

/-- `DegLe₁ d P` means every coefficient at index `> d` is zero. -/
def DegLe₁ : Nat → List Int → Prop
  | _, [] => True
  | 0, _ :: ps => ¬ IsNonzero₁ ps
  | d + 1, _ :: ps => DegLe₁ d ps

theorem eval₁_eq_zero_of_not_nonzero :
    ∀ {P : List Int}, ¬ IsNonzero₁ P → ∀ x : Int, eval₁ P x = 0 := by
  intro P
  induction P with
  | nil => intro _ _; rfl
  | cons a ps ih =>
    intro h x
    have ha : a = 0 := Classical.byContradiction (fun hne => h (Or.inl hne))
    have hps : ¬ IsNonzero₁ ps := fun hne => h (Or.inr hne)
    simp [eval₁, ha, ih hps x]

/-- Ruffini / synthetic division of `P` by `(x - r)`:
    returns `(quotient, remainder)` where `remainder = eval₁ P r`
    and `∀ x, eval₁ P x = (x - r) * eval₁ quotient x + remainder`. -/
def ruffini (r : Int) : List Int → List Int × Int
  | [] => ([], 0)
  | a :: ps =>
    let (q, rem) := ruffini r ps
    (rem :: q, a + r * rem)

theorem ruffini_rem (r : Int) (P : List Int) :
    (ruffini r P).2 = eval₁ P r := by
  induction P with
  | nil => rfl
  | cons a ps ih =>
    simp only [ruffini, eval₁]
    rw [ih]

theorem ruffini_spec (r : Int) (P : List Int) (x : Int) :
    eval₁ P x = (x - r) * eval₁ (ruffini r P).1 x + (ruffini r P).2 := by
  induction P with
  | nil =>
    simp [ruffini, eval₁]
  | cons a ps ih =>
    simp only [ruffini, eval₁]
    rw [ih]
    have h1 : x * ((x - r) * eval₁ (ruffini r ps).1 x + (ruffini r ps).2)
        = (x - r) * ((ruffini r ps).2 + x * eval₁ (ruffini r ps).1 x) + r * (ruffini r ps).2 := by
      have hd1 : x * ((x - r) * eval₁ (ruffini r ps).1 x + (ruffini r ps).2)
          = x * ((x - r) * eval₁ (ruffini r ps).1 x) + x * (ruffini r ps).2 := Int.mul_add ..
      have hd2 : (x - r) * ((ruffini r ps).2 + x * eval₁ (ruffini r ps).1 x)
          = (x - r) * (ruffini r ps).2 + (x - r) * (x * eval₁ (ruffini r ps).1 x) := Int.mul_add ..
      have hd3 : (x - r) * (ruffini r ps).2 = x * (ruffini r ps).2 - r * (ruffini r ps).2 :=
        Int.sub_mul ..
      have hcomm : x * ((x - r) * eval₁ (ruffini r ps).1 x) =
          (x - r) * (x * eval₁ (ruffini r ps).1 x) := by
        rw [← Int.mul_assoc, Int.mul_comm x (x - r), Int.mul_assoc]
      rw [hd1, hd2, hd3, hcomm]
      omega
    omega

theorem ruffini_degLe (r : Int) :
    ∀ {d : Nat} {P : List Int}, DegLe₁ (d + 1) P → DegLe₁ d (ruffini r P).1 := by
  intro d
  induction d with
  | zero =>
    intro P hdeg
    cases P with
    | nil => trivial
    | cons a ps =>
      simp only [DegLe₁] at hdeg
      simp only [ruffini, DegLe₁]
      cases ps with
      | nil =>
        simp [ruffini, IsNonzero₁]
      | cons b qs =>
        simp only [DegLe₁] at hdeg
        have hzero : ∀ {Q : List Int}, ¬ IsNonzero₁ Q → ¬ IsNonzero₁ (ruffini r Q).1 ∧ (ruffini r Q).2 = 0 := by
          intro Q
          induction Q with
          | nil => intro _; exact ⟨id, rfl⟩
          | cons c cs ihc =>
            intro hnc
            have hc0 : c = 0 := Classical.byContradiction (fun h => hnc (Or.inl h))
            have hcs0 : ¬ IsNonzero₁ cs := fun h => hnc (Or.inr h)
            have ⟨hq0, hr0⟩ := ihc hcs0
            simp only [ruffini, IsNonzero₁, hr0, hc0, Int.mul_zero, Int.add_zero]
            exact ⟨fun hor => hor.elim (fun h => h rfl) hq0, trivial⟩
        have ⟨hq0, hr0⟩ := hzero hdeg
        simp only [ruffini, IsNonzero₁, hr0]
        intro hor
        exact hor.elim (fun h => h rfl) hq0
  | succ d ih =>
    intro P hdeg
    cases P with
    | nil => trivial
    | cons a ps =>
      simp only [DegLe₁] at hdeg
      simp only [ruffini, DegLe₁]
      exact ih hdeg

theorem ruffini_nonzero_of_root (r : Int) {P : List Int}
    (hnz : IsNonzero₁ P) (hroot : eval₁ P r = 0) :
    IsNonzero₁ (ruffini r P).1 := by
  induction P with
  | nil => cases hnz
  | cons a ps ih =>
    simp only [ruffini, IsNonzero₁]
    by_cases hrem : (ruffini r ps).2 = 0
    · right
      have hps_root : eval₁ ps r = 0 := by rw [← ruffini_rem]; exact hrem
      have hps_nz : IsNonzero₁ ps := by
        cases hnz with
        | inl ha =>
          exfalso
          simp only [eval₁, hps_root, Int.mul_zero, Int.add_zero] at hroot
          exact ha hroot
        | inr h => exact h
      exact ih hps_nz hps_root
    · left
      exact hrem

/-- Number of elements of `S` that are roots of `P`. -/
def rootCount₁ (P : List Int) (S : List Int) : Nat :=
  (S.filter (fun r => decide (eval₁ P r = 0))).length

theorem rootCount₁_le_length (P : List Int) (S : List Int) :
    rootCount₁ P S ≤ S.length :=
  List.length_filter_le _ S

theorem rootCount₁_le_of_subset {P Q : List Int} {S : List Int}
    (h : ∀ r ∈ S, eval₁ P r = 0 → eval₁ Q r = 0) :
    rootCount₁ P S ≤ rootCount₁ Q S := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have hrec := ih (fun r hr => h r (List.mem_cons_of_mem x hr))
    simp only [rootCount₁, List.filter_cons]
    by_cases hp : eval₁ P x = 0
    · have hq : eval₁ Q x = 0 := h x (List.mem_cons_self ..) hp
      simp [hp, hq]
      exact hrec
    · by_cases hq : eval₁ Q x = 0
      · simp [hp, hq]
        exact Nat.le_succ_of_le hrec
      · simp [hp, hq]
        exact hrec

/-- Univariate Root Bound: a nonzero polynomial of degree `≤ d` over `ℤ`
    has at most `d` roots in any duplicate-free list `S`. -/
theorem univariate_root_bound :
    ∀ (d : Nat) (P : List Int) (S : List Int),
      S.Nodup → IsNonzero₁ P → DegLe₁ d P → rootCount₁ P S ≤ d := by
  intro d
  induction d with
  | zero =>
    intro P S hnodup hnz hdeg
    clear hnodup
    cases P with
    | nil => cases hnz
    | cons a ps =>
      simp only [DegLe₁] at hdeg
      have ha : a ≠ 0 := by
        cases hnz with
        | inl h => exact h
        | inr h => exact False.elim (hdeg h)
      have hno : ∀ x : Int, eval₁ (a :: ps) x ≠ 0 := by
        intro x
        simp only [eval₁, eval₁_eq_zero_of_not_nonzero hdeg x, Int.mul_zero, Int.add_zero]
        exact ha
      induction S with
      | nil => exact Nat.le_refl 0
      | cons r rs ihr =>
        simp only [rootCount₁, List.filter_cons, decide_eq_false (hno r), Bool.false_eq_true, ↓reduceIte]
        exact ihr
  | succ d ih =>
    intro P S hnodup hnz hdeg
    induction S with
    | nil =>
      exact Nat.zero_le _
    | cons r rs ihr =>
      have ⟨hr_notmem, hrs_nodup⟩ := List.nodup_cons.mp hnodup
      simp only [rootCount₁, List.filter_cons]
      by_cases hroot : eval₁ P r = 0
      · simp only [hroot, decide_true, ↓reduceIte, List.length_cons]
        let Q := (ruffini r P).1
        have hQ_nz : IsNonzero₁ Q := ruffini_nonzero_of_root r hnz hroot
        have hQ_deg : DegLe₁ d Q := ruffini_degLe r hdeg
        have hsub : ∀ x ∈ rs, eval₁ P x = 0 → eval₁ Q x = 0 := by
          intro x hx hPx
          have hne : x ≠ r := fun heq => hr_notmem (heq ▸ hx)
          have hspec := ruffini_spec r P x
          rw [ruffini_rem, hroot, Int.add_zero, hPx] at hspec
          have hmul : (x - r) * eval₁ Q x = 0 := hspec.symm
          cases Int.mul_eq_zero.mp hmul with
          | inl hxr => exact False.elim (hne (Int.sub_eq_zero.mp hxr))
          | inr hQx => exact hQx
        have hle1 : rootCount₁ P rs ≤ rootCount₁ Q rs := rootCount₁_le_of_subset hsub
        have hle2 : rootCount₁ Q rs ≤ d := ih Q rs hrs_nodup hQ_nz hQ_deg
        change rootCount₁ P rs + 1 ≤ d + 1
        omega
      · simp only [decide_eq_false hroot, Bool.false_eq_true, ↓reduceIte]
        exact ihr hrs_nodup

/-! ### Part 2: Multivariate Polynomials and the Schwartz–Zippel Lemma -/

/-- Prepend a coordinate `a : Int` to a point `v : Fin n → Int`. -/
def consVec {n : Nat} (a : Int) (v : Fin n → Int) : Fin (n + 1) → Int :=
  Fin.cases a v

@[simp] theorem consVec_zero {n : Nat} (a : Int) (v : Fin n → Int) :
    consVec a v 0 = a := rfl

@[simp] theorem consVec_succ {n : Nat} (a : Int) (v : Fin n → Int) (i : Fin n) :
    consVec a v i.succ = v i := rfl

/-- Recursive `n`-variable polynomial over `ℤ`:
    `MPoly 0 = Int`, and `MPoly (n + 1) = List (MPoly n)` representing `∑ x₀^j · Pⱼ(x₁, ..., x_n)`. -/
abbrev MPoly : Nat → Type
  | 0 => Int
  | n + 1 => List (MPoly n)

/-- Evaluate an `n`-variable polynomial on a point `Fin n → Int`. -/
def eval : (n : Nat) → MPoly n → (Fin n → Int) → Int
  | 0, c, _ => c
  | n + 1, P, x => eval₁ (P.map (fun q => eval n q (fun i => x i.succ))) (x 0)

/-- A multivariate polynomial is nonzero iff some coefficient is nonzero. -/
def IsNonzero : (n : Nat) → MPoly n → Prop
  | 0, c => c ≠ 0
  | n + 1, P => ∃ p ∈ P, IsNonzero n p

/-- Helper for total degree bound on a list of lower-dimensional polynomials. -/
def DegLeList {n : Nat} (rec : Nat → MPoly n → Prop) (nz : MPoly n → Prop) :
    Nat → List (MPoly n) → Prop
  | _, [] => True
  | 0, p :: ps => rec 0 p ∧ ∀ q ∈ ps, ¬ nz q
  | d + 1, p :: ps => rec (d + 1) p ∧ DegLeList rec nz d ps

/-- Total degree at most `d`. -/
def DegLe : (n : Nat) → Nat → MPoly n → Prop
  | 0, _, _ => True
  | n + 1, d, P => DegLeList (DegLe n) (IsNonzero n) d P

/-- A zero multivariate polynomial evaluates to `0` everywhere. -/
theorem eval_eq_zero_of_not_nonzero : ∀ {n : Nat} {P : MPoly n},
    ¬ IsNonzero n P → ∀ x : Fin n → Int, eval n P x = 0 := by
  intro n
  induction n with
  | zero =>
    intro c hnc _
    exact Classical.byContradiction hnc
  | succ n ih =>
    intro P hnz x
    simp only [eval]
    apply eval₁_eq_zero_of_not_nonzero
    induction P with
    | nil => intro h; exact h
    | cons p ps ihp =>
      have hp : ¬ IsNonzero n p := fun h => hnz ⟨p, List.mem_cons_self .., h⟩
      have hps : ¬ IsNonzero (n + 1) ps := fun ⟨q, hq, hqnz⟩ =>
        hnz ⟨q, List.mem_cons_of_mem p hq, hqnz⟩
      simp only [List.map_cons, IsNonzero₁]
      rintro (h1 | h2)
      · exact h1 (ih hp (fun i => x i.succ))
      · exact ihp hps h2

/-- Evaluation of a univariate instantiation `P.map (fun q => eval n q r')` equals `eval (n + 1) P`. -/
theorem eval_inst {n : Nat} (P : MPoly (n + 1)) (r₀ : Int) (r' : Fin n → Int) :
    eval₁ (P.map (fun q => eval n q r')) r₀ =
    eval (n + 1) P (consVec r₀ r') := rfl

/-- Leading nonzero term extraction for `P : MPoly (n + 1)`:
    finds the highest index `t` with `P[t]` nonzero, such that `t ≤ d`, `DegLe n (d - t) P_t`,
    and for any `r'`, `P_inst(x₀)` has degree `≤ t`, and is nonzero whenever `eval n P_t r' ≠ 0`. -/
theorem leading_term {n : Nat} :
    ∀ {d : Nat} (P : MPoly (n + 1)),
      IsNonzero (n + 1) P → DegLe (n + 1) d P →
      ∃ (t : Nat) (Pt : MPoly n),
        t ≤ d ∧
        IsNonzero n Pt ∧
        DegLe n (d - t) Pt ∧
        (∀ r' : Fin n → Int, DegLe₁ t (P.map (fun q => eval n q r'))) ∧
        (∀ r' : Fin n → Int, eval n Pt r' ≠ 0 → IsNonzero₁ (P.map (fun q => eval n q r'))) := by
  intro d P
  induction P generalizing d with
  | nil =>
    intro hnz _
    obtain ⟨_, hmem, _⟩ := hnz
    cases hmem
  | cons p ps ih =>
    intro hnz hdeg
    by_cases hps : IsNonzero (n + 1) ps
    · cases d with
      | zero =>
        obtain ⟨q, hq, hqnz⟩ := hps
        exact False.elim (hdeg.2 q hq hqnz)
      | succ d' =>
        obtain ⟨t', Pt, ht'le, hPt_nz, hPt_deg, hdeg_inst, hnz_inst⟩ := ih hps hdeg.2
        refine ⟨t' + 1, Pt, Nat.succ_le_succ ht'le, hPt_nz, ?_, ?_, ?_⟩
        · have : d' + 1 - (t' + 1) = d' - t' := by omega
          rw [this]
          exact hPt_deg
        · intro r'
          simp only [List.map_cons, DegLe₁]
          exact hdeg_inst r'
        · intro r' hPt_ev
          simp only [List.map_cons, IsNonzero₁]
          exact Or.inr (hnz_inst r' hPt_ev)
    · have hp_nz : IsNonzero n p := by
        obtain ⟨q, hq, hqnz⟩ := hnz
        cases List.mem_cons.mp hq with
        | inl heq => exact heq ▸ hqnz
        | inr hmem => exact False.elim (hps ⟨q, hmem, hqnz⟩)
      have hp_deg : DegLe n d p := by
        cases d with
        | zero => exact hdeg.1
        | succ d' => exact hdeg.1
      have hps_eval_zero : ∀ {Q : List (MPoly n)}, (∀ q ∈ Q, ¬ IsNonzero n q) →
          ∀ r' : Fin n → Int, ¬ IsNonzero₁ (Q.map (fun q => eval n q r')) := by
        intro Q
        induction Q with
        | nil => intro _ _ h; exact h
        | cons q qs ihq =>
          intro hnq r'
          have hq : ¬ IsNonzero n q := hnq q (List.mem_cons_self ..)
          have hqs : ∀ q' ∈ qs, ¬ IsNonzero n q' := fun q' hq' => hnq q' (List.mem_cons_of_mem q hq')
          have hq0 : eval n q r' = 0 := eval_eq_zero_of_not_nonzero hq r'
          simp only [List.map_cons, IsNonzero₁]
          rintro (h1 | h2)
          · exact h1 hq0
          · exact ihq hqs r' h2
      refine ⟨0, p, Nat.zero_le d, hp_nz, by simpa using hp_deg, ?_, ?_⟩
      · intro r'
        simp only [List.map_cons, DegLe₁]
        exact hps_eval_zero (fun q hq hqnz => hps ⟨q, hq, hqnz⟩) r'
      · intro r' hp_ev
        simp only [List.map_cons, IsNonzero₁]
        exact Or.inl hp_ev

/-- Grid of all tuples in `S^n` represented as a list of functions `Fin n → Int`. -/
def grid (S : List Int) : (n : Nat) → List (Fin n → Int)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (grid S n).flatMap (fun r' => S.map (fun r₀ => consVec r₀ r'))

theorem length_grid (S : List Int) (n : Nat) :
    (grid S n).length = S.length ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid, List.length_flatMap, List.length_map, Nat.pow_succ]
    have hconst : ∀ (L : List (Fin n → Int)) (c : Nat),
        (L.map (fun _ => c)).sum = L.length * c := by
      intro L c
      induction L with
      | nil => simp
      | cons _ t iht =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, iht, Nat.succ_mul]
        omega
    rw [hconst, ih]

/-- Number of roots of `P : MPoly n` in `S^n`. -/
def rootCount {n : Nat} (P : MPoly n) (S : List Int) : Nat :=
  ((grid S n).filter (fun r => decide (eval n P r = 0))).length

theorem rootCount_flatMap {α β : Type} (L : List α) (f : α → List β) (p : β → Bool) :
    ((L.flatMap f).filter p).length = (L.map (fun a => ((f a).filter p).length)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append,
               List.map_cons, List.sum_cons, ih]

/-- Helper: bounding a sum of per-element counts over a list `L` by splitting on a predicate `bad`. -/
theorem sum_split_bound {α : Type} (L : List α) (f : α → Nat) (bad : α → Bool) (A B : Nat)
    (hbad : ∀ a ∈ L, bad a = true → f a ≤ A)
    (hgood : ∀ a ∈ L, bad a = false → f a ≤ B) :
    (L.map f).sum ≤ (L.filter bad).length * A + L.length * B := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hrec := ih
      (fun x hx => hbad x (List.mem_cons_of_mem a hx))
      (fun x hx => hgood x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
    cases hba : bad a with
    | true =>
      have hfa : f a ≤ A := hbad a (List.mem_cons_self ..) hba
      simp only [↓reduceIte, List.length_cons]
      have hmul1 : ((t.filter bad).length + 1) * A = (t.filter bad).length * A + A :=
        Nat.succ_mul _ _
      have hmul2 : (t.length + 1) * B = t.length * B + B := Nat.succ_mul _ _
      omega
    | false =>
      have hfa : f a ≤ B := hgood a (List.mem_cons_self ..) hba
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmul2 : (t.length + 1) * B = t.length * B + B := Nat.succ_mul _ _
      omega

/-- **Schwartz–Zippel Lemma** (DeMillo–Lipton 1978, Zippel 1979, Schwartz 1980):
    For any nonzero `n`-variable polynomial `P` (`n ≥ 1`) of total degree `≤ d` over `ℤ`,
    and any duplicate-free finite set `S ⊆ ℤ`, the number of roots of `P` in `S^n` is at most
    `d * |S|^(n - 1)`. -/
theorem schwartz_zippel :
    ∀ (n : Nat) (P : MPoly (n + 1)) (d : Nat) (S : List Int),
      S.Nodup → IsNonzero (n + 1) P → DegLe (n + 1) d P →
      rootCount P S ≤ d * S.length ^ n := by
  intro n
  induction n with
  | zero =>
    intro P d S hnodup hnz hdeg
    have hcount : rootCount P S = rootCount₁ P S := by
      simp only [rootCount, rootCount₁, grid, List.flatMap_cons, List.flatMap_nil,
                 List.append_nil, List.filter_map, List.length_map]
      congr 1
      have hfun : ((fun r => decide (eval 1 P r = 0)) ∘ (fun r₀ => consVec r₀ (fun i => Fin.elim0 i))) =
                  (fun r₀ => decide (eval₁ P r₀ = 0)) := by
        funext r₀
        simp [Function.comp_apply, eval, consVec_zero]
        rfl
      rw [hfun]
    have hnz1 : IsNonzero₁ P := by
      clear hcount hdeg hnodup
      induction P with
      | nil =>
        obtain ⟨_, hm, _⟩ := hnz
        cases hm
      | cons a ps ihp =>
        obtain ⟨q, hq, hqnz⟩ := hnz
        cases List.mem_cons.mp hq with
        | inl heq => exact Or.inl (heq ▸ hqnz)
        | inr hmem => exact Or.inr (ihp ⟨q, hmem, hqnz⟩)
    have hdeg1 : DegLe₁ d P := by
      clear hcount hnz1 hnz hnodup
      induction P generalizing d with
      | nil => simp [DegLe₁]
      | cons a ps ihp =>
        cases d with
        | zero =>
          simp only [DegLe, DegLeList] at hdeg
          simp only [DegLe₁]
          intro h1
          have haux : ∀ {Q : List Int}, (∀ q ∈ Q, ¬ (q ≠ 0)) → ¬ IsNonzero₁ Q := by
            intro Q
            induction Q with
            | nil => intro _ h; exact h
            | cons b qs ihq =>
              intro hall
              rintro (hb | hqs)
              · exact hall b (List.mem_cons_self ..) hb
              · exact ihq (fun q hq => hall q (List.mem_cons_of_mem b hq)) hqs
          exact haux hdeg.2 h1
        | succ d' =>
          simp only [DegLe, DegLeList] at hdeg
          simp only [DegLe₁]
          exact ihp d' hdeg.2
    rw [hcount, Nat.pow_zero, Nat.mul_one]
    exact univariate_root_bound d P S hnodup hnz1 hdeg1
  | succ n ih =>
    intro P d S hnodup hnz hdeg
    obtain ⟨t, Pt, htle, hPt_nz, hPt_deg, hdeg_inst, hnz_inst⟩ := leading_term P hnz hdeg
    unfold rootCount
    simp only [grid]
    rw [rootCount_flatMap]
    let f : (Fin (n + 1) → Int) → Nat := fun r' =>
      ((S.map (fun r₀ => consVec r₀ r')).filter (fun r => decide (eval (n + 2) P r = 0))).length
    let bad : (Fin (n + 1) → Int) → Bool := fun r' => decide (eval (n + 1) Pt r' = 0)
    have hf_eq : ∀ r', f r' = rootCount₁ (P.map (fun q => eval (n + 1) q r')) S := by
      intro r'
      simp only [f, rootCount₁, List.filter_map, List.length_map]
      rfl
    have hsplit := sum_split_bound (grid S (n + 1)) f bad S.length t
      (fun r' _ _ => by
        rw [hf_eq]
        exact rootCount₁_le_length _ S)
      (fun r' _ hgood => by
        rw [hf_eq]
        have hPt_ne : eval (n + 1) Pt r' ≠ 0 := of_decide_eq_false hgood
        exact univariate_root_bound t _ S hnodup (hnz_inst r' hPt_ne) (hdeg_inst r'))
    have hbad_bound : ((grid S (n + 1)).filter bad).length ≤ (d - t) * S.length ^ n :=
      ih Pt (d - t) S hnodup hPt_nz hPt_deg
    have hlen_grid : (grid S (n + 1)).length = S.length ^ (n + 1) := length_grid S (n + 1)
    have hpow : S.length ^ (n + 1) = S.length ^ n * S.length := Nat.pow_succ _ _
    have hmul_bad : ((grid S (n + 1)).filter bad).length * S.length ≤
        (d - t) * S.length ^ (n + 1) := by
      calc ((grid S (n + 1)).filter bad).length * S.length
          ≤ ((d - t) * S.length ^ n) * S.length := Nat.mul_le_mul_right S.length hbad_bound
        _ = (d - t) * (S.length ^ n * S.length) := Nat.mul_assoc ..
        _ = (d - t) * S.length ^ (n + 1) := by rw [← hpow]
    have htot : (d - t) * S.length ^ (n + 1) + S.length ^ (n + 1) * t = d * S.length ^ (n + 1) := by
      rw [Nat.mul_comm (S.length ^ (n + 1)) t, ← Nat.add_mul]
      congr 1
      omega
    rw [hlen_grid] at hsplit
    exact Nat.le_trans hsplit (by omega)

#print axioms univariate_root_bound
#print axioms schwartz_zippel

end ComplexityTheory.SchwartzZippel
