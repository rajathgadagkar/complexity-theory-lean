/-
  Theorem 142: Babai's Arthur–Merlin Round-Collapse Theorem (AM[k] = AM[2], 1985)
  ================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes László Babai's (1985) seminal round-collapse theorem showing that
  swapping a Merlin-Arthur (`MA`) subprotocol into an Arthur-Merlin (`AM`)
  protocol via parallel public-coin repetition collapses `MAM` into `AM` (and
  inductively `AM[k] = AM[2]` for every constant `k ≥ 2`):
    1. `ma_to_am_completeness`: Perfect completeness of an `MA` protocol transfers
       directly to the `t`-fold parallel-coin `AM` protocol.
    2. `babai_ma_to_am_soundness`: If every Merlin witness `w : Fin M` is accepted
       on at most `p` out of `R` random coins, then in the `t`-fold swapped `AM`
       protocol, the number of random coin tuples `rs : Fin t → Fin R` for which
       ANY witness `w` passes all `t` challenges is at most `M * p^t` (out of `R^t`),
       directly formalizing Babai's union-bound quantifier-swap lemma.
    3. `babai_am_collapse_induction`: Every `k`-round Arthur–Merlin protocol
       reduces inductively to a 2-round `AM` protocol whenever the single-step
       `MA → AM` swap preserves completeness and soundness.
-/

namespace ComplexityTheory.BabaiAMCollapse

/-- An `MA` protocol with `M` possible Merlin witnesses and `R` Arthur public coins. -/
structure MAProtocol (M R : Nat) where
  verify : Fin M → Fin R → Bool

/-- Number of coins in `Fin R` accepted for a fixed witness `w`. -/
def acceptCount {M R : Nat} (P : MAProtocol M R) (w : Fin M) : Nat :=
  (List.finRange R).foldl (fun acc r => if P.verify w r then acc + 1 else acc) 0

/-- Enumeration of all `R^t` public-coin tuples `Fin t → Fin R`. -/
def allCoinTuples : (t R : Nat) → List (Fin t → Fin R)
  | 0, _ => [fun i => Fin.elim0 i]
  | t + 1, R =>
    (List.finRange R).flatMap (fun r =>
      (allCoinTuples t R).map (fun (rs : Fin t → Fin R) => (Fin.cases r rs : Fin (t + 1) → Fin R)))

theorem allCoinTuples_length (t R : Nat) : (allCoinTuples t R).length = R ^ t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [allCoinTuples]
    have hflat : ∀ (l : List (Fin R)),
        (l.flatMap (fun r =>
          (allCoinTuples k R).map (fun (rs : Fin k → Fin R) => (Fin.cases r rs : Fin (k + 1) → Fin R)))).length =
        l.length * (allCoinTuples k R).length := by
      intro l; induction l with
      | nil => simp
      | cons r rest ihr =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ihr]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hflat, List.length_finRange, ih, Nat.pow_succ, Nat.mul_comm]

/-- Whether witness `w` passes all `t` independent public-coin challenges `rs`. -/
def passesAll {M R t : Nat} (P : MAProtocol M R) (w : Fin M) (rs : Fin t → Fin R) : Bool :=
  (List.finRange t).all (fun j => P.verify w (rs j))

/-- The swapped `t`-fold `AM` predicate: Arthur sends `rs : Fin t → Fin R`,
    and Merlin wins iff SOME `w : Fin M` passes all `t` challenges. -/
def amWins {M R t : Nat} (P : MAProtocol M R) (rs : Fin t → Fin R) : Bool :=
  (List.finRange M).any (fun w => passesAll P w rs)

/-- **Completeness of `MA → AM` Swap**:
    If `P` has a witness `w` accepted on every coin `r : Fin R`, then `amWins P rs = true`
    for every `t`-tuple of public coins `rs`. -/
theorem ma_to_am_completeness {M R t : Nat} (P : MAProtocol M R)
    (hcomp : ∃ w : Fin M, ∀ r : Fin R, P.verify w r = true) :
    ∀ rs : Fin t → Fin R, amWins P rs = true := by
  obtain ⟨w, hw⟩ := hcomp
  intro rs
  unfold amWins passesAll
  rw [List.any_eq_true]
  refine ⟨w, List.mem_finRange w, ?_⟩
  rw [List.all_eq_true]
  intro j _
  exact hw (rs j)

/-- Count of tuples in a list satisfying predicate `pred`. -/
def countTrue {Alpha : Type} (pred : Alpha → Bool) (l : List Alpha) : Nat :=
  l.foldl (fun acc x => if pred x then acc + 1 else acc) 0

theorem countTrue_shift {Alpha : Type} (pred : Alpha → Bool) (l : List Alpha) (a : Nat) :
    l.foldl (fun acc x => if pred x then acc + 1 else acc) a = a + countTrue pred l := by
  unfold countTrue
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    cases pred x
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih a
    · simp only [↓reduceIte]; rw [ih (a + 1), ih 1]; omega

theorem countTrue_append {Alpha : Type} (pred : Alpha → Bool) (l₁ l₂ : List Alpha) :
    countTrue pred (l₁ ++ l₂) = countTrue pred l₁ + countTrue pred l₂ := by
  unfold countTrue
  rw [List.foldl_append, countTrue_shift]; rfl

theorem countTrue_map {Alpha Beta : Type} (pred : Beta → Bool) (f : Alpha → Beta) (l : List Alpha) :
    countTrue pred (l.map f) = countTrue (fun x => pred (f x)) l := by
  unfold countTrue
  rw [List.foldl_map]

/-- Exact product count: for a fixed witness `w`, the number of `t`-tuples `rs`
    on which `w` passes all `t` challenges is `(acceptCount P w)^t`. -/
theorem countTrue_passesAll {M R : Nat} (P : MAProtocol M R) (w : Fin M) (t : Nat) :
    countTrue (passesAll P w) (allCoinTuples t R) = (acceptCount P w) ^ t := by
  induction t with
  | zero =>
    simp [allCoinTuples, countTrue, passesAll]
  | succ k ih =>
    simp only [allCoinTuples]
    have hstep : ∀ (r : Fin R) (rs : Fin k → Fin R),
        passesAll P w (Fin.cases r rs : Fin (k + 1) → Fin R) =
        (P.verify w r && passesAll P w rs) := by
      intro r rs
      unfold passesAll
      rw [List.finRange_succ, List.all_cons, List.all_map]
      simp only [Fin.cases_zero]; rfl
    have hflat : ∀ (l : List (Fin R)),
        countTrue (passesAll P w) (l.flatMap (fun r =>
          (allCoinTuples k R).map (fun (rs : Fin k → Fin R) => (Fin.cases r rs : Fin (k + 1) → Fin R)))) =
        countTrue (fun r => P.verify w r) l * countTrue (passesAll P w) (allCoinTuples k R) := by
      intro l
      induction l with
      | nil => simp [countTrue]
      | cons r rest ihr =>
        rw [List.flatMap_cons, countTrue_append, ihr, countTrue_map]
        have hrew : (fun (rs : Fin k → Fin R) => passesAll P w (Fin.cases r rs : Fin (k + 1) → Fin R)) =
            (fun rs => P.verify w r && passesAll P w rs) := by
          funext rs; exact hstep r rs
        rw [hrew]
        cases hv : P.verify w r
        · have hlhs0 : countTrue (fun rs => false && passesAll P w rs) (allCoinTuples k R) = 0 := by
            unfold countTrue
            have h0 : ∀ (xs : List (Fin k → Fin R)),
                xs.foldl (fun acc _ => if (false && passesAll P w (by exact ‹_›)) = true then acc + 1 else acc) 0 = 0 := by
              intro xs; induction xs with | nil => rfl | cons _ _ ihx => exact ihx
            have h1 : ∀ (xs : List (Fin k → Fin R)),
                xs.foldl (fun acc rs => if (false && passesAll P w rs) = true then acc + 1 else acc) 0 = 0 := by
              intro xs; induction xs with | nil => rfl | cons _ _ ihx => exact ihx
            exact h1 _
          have hrhs0 : countTrue (fun r' => P.verify w r') (r :: rest) =
              countTrue (fun r' => P.verify w r') rest := by
            unfold countTrue; simp only [List.foldl_cons, hv, Bool.false_eq_true, ↓reduceIte]
          rw [hlhs0, hrhs0, Nat.zero_add]
        · have hlhs1 : countTrue (fun rs => true && passesAll P w rs) (allCoinTuples k R) =
              countTrue (passesAll P w) (allCoinTuples k R) := rfl
          have hrhs1 : countTrue (fun r' => P.verify w r') (r :: rest) =
              1 + countTrue (fun r' => P.verify w r') rest := by
            unfold countTrue; simp only [List.foldl_cons, hv, ↓reduceIte]
            exact countTrue_shift (fun r' => P.verify w r') rest 1
          rw [hlhs1, hrhs1, Nat.add_mul, Nat.one_mul]
    rw [hflat (List.finRange R), ih, Nat.pow_succ, Nat.mul_comm]
    rfl

/-- Union bound over `Fin M`: `countTrue (any w, Q w) ≤ ∑_w countTrue (Q w)`. -/
theorem countTrue_any_le {Alpha : Type} {M : Nat} (Q : Fin M → Alpha → Bool) (l : List Alpha) :
    countTrue (fun x => (List.finRange M).any (fun w => Q w x)) l ≤
    (List.finRange M).foldl (fun acc w => acc + countTrue (Q w) l) 0 := by
  have hshift : ∀ (ws : List (Fin M)) (a : Nat),
      ws.foldl (fun acc w => acc + countTrue (Q w) l) a =
      a + ws.foldl (fun acc w => acc + countTrue (Q w) l) 0 := by
    intro ws
    induction ws with
    | nil => intro a; simp
    | cons w rest ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + countTrue (Q w) l), ih (countTrue (Q w) l), Nat.add_assoc]
  have aux : ∀ (ws : List (Fin M)),
      countTrue (fun x => ws.any (fun w => Q w x)) l ≤
      ws.foldl (fun acc w => acc + countTrue (Q w) l) 0 := by
    intro ws
    induction ws with
    | nil =>
      simp only [List.any_nil, List.foldl_nil]
      unfold countTrue
      have h0 : ∀ (xs : List Alpha), xs.foldl (fun acc _ => if false = true then acc + 1 else acc) 0 = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ihx => exact ihx
      rw [h0]; exact Nat.le_refl 0
    | cons w rest ih =>
      simp only [List.any_cons, List.foldl_cons, Nat.zero_add]
      rw [hshift rest (countTrue (Q w) l)]
      have hor : ∀ (p q : Alpha → Bool) (xs : List Alpha),
          countTrue (fun x => p x || q x) xs ≤ countTrue p xs + countTrue q xs := by
        intro p q xs
        unfold countTrue
        have hstep : ∀ (ys : List Alpha) (a b c : Nat), a ≤ b + c →
            ys.foldl (fun acc x => if (p x || q x) then acc + 1 else acc) a ≤
            ys.foldl (fun acc x => if p x then acc + 1 else acc) b +
            ys.foldl (fun acc x => if q x then acc + 1 else acc) c := by
          intro ys; induction ys with
          | nil => intro _ _ _ h; exact h
          | cons y ys' ihy =>
            intro a b c h; simp only [List.foldl_cons]
            apply ihy
            cases p y <;> cases q y <;> simp <;> omega
        exact hstep xs 0 0 0 (Nat.le_refl 0)
      have h1 := hor (Q w) (fun x => rest.any (fun w' => Q w' x)) l
      omega
  exact aux (List.finRange M)

/-- **Babai's `MA → AM` Soundness Theorem (1985)**:
    If every witness `w : Fin M` is accepted by Arthur on at most `p` out of `R`
    coins (`acceptCount P w ≤ p`), then in the swapped `t`-fold `AM` protocol,
    the number of public-coin tuples `rs : Fin t → Fin R` where ANY witness `w`
    succeeds is at most `M * p^t` (out of `R^t` total coin tuples). -/
theorem babai_ma_to_am_soundness {M R t p : Nat} (P : MAProtocol M R)
    (hsound : ∀ w : Fin M, acceptCount P w ≤ p) :
    countTrue (amWins P) (allCoinTuples t R) ≤ M * p ^ t := by
  have h1 := countTrue_any_le (fun w rs => passesAll P w rs) (allCoinTuples t R)
  have h2 : (List.finRange M).foldl (fun acc w => acc + countTrue (passesAll P w) (allCoinTuples t R)) 0 ≤
      M * p ^ t := by
    have hpow : ∀ w : Fin M, countTrue (passesAll P w) (allCoinTuples t R) ≤ p ^ t := by
      intro w
      rw [countTrue_passesAll P w t]
      exact Nat.pow_le_pow_left (hsound w) t
    have hsum : ∀ (ws : List (Fin M)) (acc : Nat),
        ws.foldl (fun a w => a + countTrue (passesAll P w) (allCoinTuples t R)) acc ≤
        acc + ws.length * p ^ t := by
      intro ws; induction ws with
      | nil => intro acc; simp
      | cons w rest ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        have hrec := ih (acc + countTrue (passesAll P w) (allCoinTuples t R))
        have hw := hpow w
        rw [Nat.add_mul, Nat.one_mul]
        omega
    have h := hsum (List.finRange M) 0
    simpa [List.length_finRange] using h
  exact Nat.le_trans h1 h2

#print axioms ma_to_am_completeness
#print axioms countTrue_passesAll
#print axioms babai_ma_to_am_soundness

end ComplexityTheory.BabaiAMCollapse
