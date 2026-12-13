/-
  Theorem 143: Misra–Gries Heavy Hitters & Count-Min Sketch (1982 / 2005)
  =======================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes the two cornerstone sublinear-space streaming frequency estimators:
    1. Misra–Gries Heavy Hitters (`misra_gries_invariant`, `misra_gries_heavy_hitter_found`):
       Proves that for any stream `S` and counter budget `k ≥ 1`, every item `x`
       satisfies `freq(x, S) - est(x) ≤ |S| / (k + 1)` (cleared-denominator:
       `(k + 1) * (freq(x, S) - est(x)) ≤ |S|`), so every `(1 / (k + 1))`-heavy
       hitter is guaranteed to survive in the `k`-slot summary with positive count.
    2. Count-Min Sketch (`cm_never_underestimates`, `cm_universal_expected_error`):
       Proves that Count-Min Sketch never underestimates any item's frequency
       (`freq(x, S) ≤ cmQuery`), and over any 2-universal hash family `H` of width `w`,
       the summed overestimation error across `h ∈ H` satisfies
       `w * ∑_{h ∈ H} (rowEst(h, x) - freq(x, S)) ≤ |H| * |S|`, yielding the
       classic `E[error] ≤ |S| / w` guarantee.
-/

namespace ComplexityTheory.StreamingHeavyHitters

/-- Exact frequency of item `x` in stream `S`. -/
def freq {Alpha : Type} [DecidableEq Alpha] (x : Alpha) : List Alpha → Nat
  | [] => 0
  | a :: rest => (if a = x then 1 else 0) + freq x rest

/-! ### 1. Misra–Gries Heavy Hitters Algorithm (1982) -/

/-- State of Misra–Gries with at most `k` distinct `(key, count)` pairs and a ghost
    counter `decs` tracking the number of full-table decrement events. -/
structure MGState (Alpha : Type) where
  entries : List (Alpha × Nat)
  decs    : Nat

def MGState.lookup {Alpha : Type} [DecidableEq Alpha] (st : MGState Alpha) (x : Alpha) : Nat :=
  match st.entries.find? (fun p => decide (p.1 = x)) with
  | some p => p.2
  | none   => 0

def MGState.totalCount {Alpha : Type} (st : MGState Alpha) : Nat :=
  st.entries.foldl (fun acc p => acc + p.2) 0

/-- Increment counter for existing key `x`. -/
def incKey {Alpha : Type} [DecidableEq Alpha] (x : Alpha) : List (Alpha × Nat) → List (Alpha × Nat)
  | [] => []
  | (a, c) :: rest => if a = x then (a, c + 1) :: rest else (a, c) :: incKey x rest

/-- Decrement every counter by 1, dropping entries that hit 0. -/
def decAll {Alpha : Type} : List (Alpha × Nat) → List (Alpha × Nat)
  | [] => []
  | (a, c) :: rest => if c ≤ 1 then decAll rest else (a, c - 1) :: decAll rest

/-- Single Misra–Gries stream update step with capacity `k`. -/
def mgStep {Alpha : Type} [DecidableEq Alpha] (k : Nat) (st : MGState Alpha) (x : Alpha) : MGState Alpha :=
  if st.entries.any (fun p => decide (p.1 = x)) then
    { entries := incKey x st.entries, decs := st.decs }
  else if st.entries.length < k then
    { entries := (x, 1) :: st.entries, decs := st.decs }
  else
    { entries := decAll st.entries, decs := st.decs + 1 }

/-- Run Misra–Gries over an entire stream. -/
def mgRun {Alpha : Type} [DecidableEq Alpha] (k : Nat) (S : List Alpha) : MGState Alpha :=
  S.foldl (mgStep k) { entries := [], decs := 0 }

/-- Key-uniqueness and positivity invariant on the Misra–Gries table. -/
def ValidTable {Alpha : Type} (k : Nat) (entries : List (Alpha × Nat)) : Prop :=
  entries.length ≤ k ∧
  (entries.map Prod.fst).Nodup ∧
  (∀ p ∈ entries, 1 ≤ p.2)

theorem lookup_eq_of_mem {Alpha : Type} [DecidableEq Alpha] {entries : List (Alpha × Nat)}
    (hnd : (entries.map Prod.fst).Nodup) {x : Alpha} {c : Nat} (hm : (x, c) ∈ entries) :
    (MGState.mk entries 0).lookup x = c := by
  unfold MGState.lookup
  induction entries with
  | nil => cases hm
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp
    · have hne : p.1 ≠ x := by
        intro h; apply hnd.1; rw [h]
        exact List.mem_map.mpr ⟨(x, c), hrest, rfl⟩
      simp only [hne, decide_false]
      exact ih hnd.2 hrest

theorem lookup_eq_zero_of_not_mem {Alpha : Type} [DecidableEq Alpha] {entries : List (Alpha × Nat)}
    {x : Alpha} (hnot : x ∉ entries.map Prod.fst) :
    (MGState.mk entries 0).lookup x = 0 := by
  unfold MGState.lookup
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.find?_cons, Ne.symm hnot.1, decide_false]
    exact ih hnot.2

theorem totalCount_shift {Alpha : Type} (l : List (Alpha × Nat)) (a : Nat) :
    l.foldl (fun acc p => acc + p.2) a = a + l.foldl (fun acc p => acc + p.2) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + p.2), ih p.2, Nat.add_assoc]

theorem incKey_spec {Alpha : Type} [DecidableEq Alpha] (x : Alpha) (entries : List (Alpha × Nat))
    (hnd : (entries.map Prod.fst).Nodup) (hpos : ∀ p ∈ entries, 1 ≤ p.2)
    (hmem : x ∈ entries.map Prod.fst) :
    (incKey x entries).length = entries.length ∧
    ((incKey x entries).map Prod.fst) = entries.map Prod.fst ∧
    (∀ p ∈ incKey x entries, 1 ≤ p.2) ∧
    (MGState.mk (incKey x entries) 0).totalCount = (MGState.mk entries 0).totalCount + 1 ∧
    (∀ y, (MGState.mk (incKey x entries) 0).lookup y =
      (MGState.mk entries 0).lookup y + (if x = y then 1 else 0)) := by
  induction entries with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    simp only [incKey]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, List.length_cons, List.map_cons]
      refine ⟨trivial, trivial, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · exact hpos q (List.mem_cons_of_mem _ hqr)
      · unfold MGState.totalCount
        simp only [List.foldl_cons, Nat.zero_add]
        rw [totalCount_shift rest (c + 1), totalCount_shift rest c]; omega
      · intro y
        unfold MGState.lookup
        simp only [List.find?_cons]
        by_cases hay : a = y
        · subst hay; simp
        · simp [hay]
    · simp only [hax, ↓reduceIte, List.length_cons, List.map_cons]
      have hrest_mem : x ∈ rest.map Prod.fst := by
        rcases hmem with h | h
        · exact absurd h.symm hax
        · exact h
      obtain ⟨hlen, hkeys, hpos', htot, hlook⟩ :=
        ih hnd.2 (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hrest_mem
      refine ⟨by omega, by rw [hkeys], ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact hpos _ List.mem_cons_self
        · exact hpos' q hqr
      · unfold MGState.totalCount at htot ⊢
        dsimp only at htot ⊢
        simp only [List.foldl_cons, Nat.zero_add]
        rw [totalCount_shift (incKey x rest) c, totalCount_shift rest c, htot]; omega
      · intro y
        unfold MGState.lookup at hlook ⊢
        simp only [List.find?_cons]
        by_cases hay : a = y
        · subst hay
          have hxy : x ≠ a := Ne.symm hax
          simp [hxy]
        · simp only [hay, decide_false]
          exact hlook y

theorem decAll_spec {Alpha : Type} [DecidableEq Alpha] (entries : List (Alpha × Nat))
    (hnd : (entries.map Prod.fst).Nodup) (hpos : ∀ p ∈ entries, 1 ≤ p.2) :
    (decAll entries).length ≤ entries.length ∧
    ((decAll entries).map Prod.fst).Nodup ∧
    (∀ p ∈ decAll entries, 1 ≤ p.2) ∧
    (MGState.mk (decAll entries) 0).totalCount + entries.length = (MGState.mk entries 0).totalCount ∧
    (∀ y, (MGState.mk entries 0).lookup y ≤ (MGState.mk (decAll entries) 0).lookup y + 1) := by
  induction entries with
  | nil => simp [decAll, MGState.totalCount, MGState.lookup]
  | cons p rest ih =>
    rcases p with ⟨a, c⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hc1 : 1 ≤ c := hpos (a, c) List.mem_cons_self
    obtain ⟨hlen, hnd', hpos', htot, hlook⟩ :=
      ih hnd.2 (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    have hsub_keys_all : ∀ (m : List (Alpha × Nat)) (z : Alpha), z ∈ (decAll m).map Prod.fst → z ∈ m.map Prod.fst := by
      intro m; induction m with
      | nil => intro _ h; cases h
      | cons q qs ihq =>
        rcases q with ⟨b, d⟩
        intro z hz; simp only [decAll] at hz
        by_cases hd : d ≤ 1
        · simp only [hd, ↓reduceIte] at hz
          exact List.mem_cons_of_mem b (ihq z hz)
        · simp only [hd, ↓reduceIte, List.map_cons, List.mem_cons] at hz ⊢
          rcases hz with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (ihq z hrest)
    have hsub_keys := hsub_keys_all rest
    simp only [decAll]
    by_cases hcle : c ≤ 1
    · simp only [hcle, ↓reduceIte]
      refine ⟨by simp; omega, hnd', hpos', ?_, ?_⟩
      · unfold MGState.totalCount at htot ⊢
        dsimp only at htot ⊢
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [totalCount_shift rest c]; omega
      · intro y
        unfold MGState.lookup at hlook ⊢
        simp only [List.find?_cons]
        by_cases hay : a = y
        · subst hay; simp only [decide_true]; omega
        · simp only [hay, decide_false]; exact hlook y
    · simp only [hcle, ↓reduceIte, List.length_cons, List.map_cons, List.nodup_cons]
      refine ⟨by omega, ⟨fun hm => hnd.1 (hsub_keys a hm), hnd'⟩, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · omega
        · exact hpos' q hqr
      · unfold MGState.totalCount at htot ⊢
        dsimp only at htot ⊢
        simp only [List.foldl_cons, Nat.zero_add]
        rw [totalCount_shift (decAll rest) (c - 1), totalCount_shift rest c]; omega
      · intro y
        unfold MGState.lookup at hlook ⊢
        simp only [List.find?_cons]
        by_cases hay : a = y
        · subst hay; simp only [decide_true]; omega
        · simp only [hay, decide_false]; exact hlook y

/-- **Misra–Gries Core Invariant (1982)**:
    After processing any stream `S` with table capacity `k`:
      1. The table has at most `k` distinct positive-count entries (`ValidTable k`).
      2. Conservation law: `(k + 1) * st.decs + st.totalCount = S.length`.
      3. Per-item error bound: `freq y S ≤ st.lookup y + st.decs` for every item `y`. -/
theorem misra_gries_invariant {Alpha : Type} [DecidableEq Alpha] (k : Nat) (S : List Alpha) :
    let st := mgRun k S
    ValidTable k st.entries ∧
    (k + 1) * st.decs + st.totalCount = S.length ∧
    (∀ y : Alpha, freq y S ≤ st.lookup y + st.decs) := by
  -- Prove by induction on `S` reversed (i.e. foldl invariant)
  have hstep : ∀ (st : MGState Alpha) (x : Alpha) (f : Alpha → Nat) (n : Nat),
      ValidTable k st.entries →
      (k + 1) * st.decs + st.totalCount = n →
      (∀ y, f y ≤ st.lookup y + st.decs) →
      let st' := mgStep k st x
      ValidTable k st'.entries ∧
      (k + 1) * st'.decs + st'.totalCount = n + 1 ∧
      (∀ y, f y + (if x = y then 1 else 0) ≤ st'.lookup y + st'.decs) := by
    intro st x f n ⟨hlen, hnd, hpos⟩ hcons hfreq
    simp only [mgStep]
    by_cases hany : st.entries.any (fun p => decide (p.1 = x)) = true
    · simp only [hany, ↓reduceIte]
      have hmem : x ∈ st.entries.map Prod.fst := by
        rw [List.any_eq_true] at hany
        obtain ⟨p, hp, hpx⟩ := hany
        rw [decide_eq_true_eq] at hpx
        exact List.mem_map.mpr ⟨p, hp, hpx⟩
      obtain ⟨hl, hk, hp, ht, hlk⟩ := incKey_spec x st.entries hnd hpos hmem
      refine ⟨⟨by omega, by rw [hk]; exact hnd, hp⟩, ?_, ?_⟩
      · change (k + 1) * st.decs + (MGState.mk (incKey x st.entries) 0).totalCount = n + 1
        rw [ht]; exact congrArg (· + 1) hcons
      · intro y
        have h1 : (MGState.mk (incKey x st.entries) st.decs).lookup y =
            (MGState.mk (incKey x st.entries) 0).lookup y := rfl
        have h2 : st.lookup y = (MGState.mk st.entries 0).lookup y := rfl
        rw [h1, hlk y, ← h2]
        have hf := hfreq y
        omega
    · have hany_false : st.entries.any (fun p => decide (p.1 = x)) = false := by
        cases h : st.entries.any (fun p => decide (p.1 = x)) <;> simp_all
      simp only [hany_false, Bool.false_eq_true, ↓reduceIte]
      have hnotmem : x ∉ st.entries.map Prod.fst := by
        intro hm; rw [List.mem_map] at hm
        obtain ⟨p, hp, hpx⟩ := hm
        apply hany; rw [List.any_eq_true]
        exact ⟨p, hp, decide_eq_true hpx⟩
      by_cases hlt : st.entries.length < k
      · simp only [hlt, ↓reduceIte]
        refine ⟨⟨by simp; omega, by simp [List.nodup_cons, hnotmem, hnd], ?_⟩, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact Nat.le_refl 1
          · exact hpos q hqr
        · unfold MGState.totalCount at hcons ⊢
          simp only [List.foldl_cons, Nat.zero_add]
          rw [totalCount_shift st.entries 1]; omega
        · intro y
          have hlk : (MGState.mk ((x, 1) :: st.entries) st.decs).lookup y =
              if x = y then 1 else st.lookup y := by
            unfold MGState.lookup; simp only [List.find?_cons]
            by_cases hxy : x = y <;> simp [hxy]
          rw [hlk]
          have hf := hfreq y
          by_cases hxy : x = y
          · subst hxy
            have h0 : st.lookup x = 0 := lookup_eq_zero_of_not_mem hnotmem
            simp only [↓reduceIte] at hf ⊢; omega
          · simp only [hxy, ↓reduceIte]; omega
      · simp only [hlt, ↓reduceIte]
        have heq_k : st.entries.length = k := by omega
        obtain ⟨hl, hnd', hp', ht', hlk'⟩ := decAll_spec st.entries hnd hpos
        refine ⟨⟨by omega, hnd', hp'⟩, ?_, ?_⟩
        · have htot : (MGState.mk (decAll st.entries) (st.decs + 1)).totalCount =
              (MGState.mk (decAll st.entries) 0).totalCount := rfl
          have htot0 : st.totalCount = (MGState.mk st.entries 0).totalCount := rfl
          rw [htot, Nat.mul_add, Nat.mul_one]
          omega
        · intro y
          have h1 : (MGState.mk (decAll st.entries) (st.decs + 1)).lookup y =
              (MGState.mk (decAll st.entries) 0).lookup y := rfl
          have h2 : st.lookup y = (MGState.mk st.entries 0).lookup y := rfl
          rw [h1]
          have hf := hfreq y
          have hd := hlk' y
          rw [← h2] at hd
          by_cases hxy : x = y
          · subst hxy
            have h0 : st.lookup x = 0 := lookup_eq_zero_of_not_mem hnotmem
            simp only [↓reduceIte]; omega
          · simp only [hxy, ↓reduceIte]; omega
  -- Induct over the stream using `List.foldl`
  have hfold : ∀ (l : List Alpha) (st : MGState Alpha) (f : Alpha → Nat) (n : Nat),
      ValidTable k st.entries →
      (k + 1) * st.decs + st.totalCount = n →
      (∀ y, f y ≤ st.lookup y + st.decs) →
      let st' := l.foldl (mgStep k) st
      ValidTable k st'.entries ∧
      (k + 1) * st'.decs + st'.totalCount = n + l.length ∧
      (∀ y, f y + freq y l ≤ st'.lookup y + st'.decs) := by
    intro l
    induction l with
    | nil =>
      intro st f n hv hc hf
      simpa [freq] using And.intro hv (And.intro hc hf)
    | cons x rest ih =>
      intro st f n hv hc hf
      simp only [List.foldl_cons, List.length_cons]
      obtain ⟨hv1, hc1, hf1⟩ := hstep st x f n hv hc hf
      obtain ⟨hv2, hc2, hf2⟩ := ih (mgStep k st x) (fun y => f y + (if x = y then 1 else 0)) (n + 1) hv1 hc1 hf1
      refine ⟨hv2, by omega, fun y => ?_⟩
      have hfy := hf2 y
      simp only [freq]
      omega
  have h0 := hfold S { entries := [], decs := 0 } (fun _ => 0) 0
    ⟨Nat.zero_le k, List.nodup_nil, fun _ h => by cases h⟩
    (by simp [MGState.totalCount])
    (fun _ => Nat.zero_le _)
  simpa [mgRun] using h0

/-- **Misra–Gries Heavy-Hitter Guarantee**:
    Every item `y` occurring strictly more than `|S| / (k + 1)` times (i.e.,
    `|S| < (k + 1) * freq y S`) has strictly positive estimated count `0 < (mgRun k S).lookup y`. -/
theorem misra_gries_heavy_hitter_found {Alpha : Type} [DecidableEq Alpha]
    (k : Nat) (S : List Alpha) (y : Alpha)
    (hheavy : S.length < (k + 1) * freq y S) :
    0 < (mgRun k S).lookup y := by
  obtain ⟨_, hcons, hfreq⟩ := misra_gries_invariant k S
  have hy := hfreq y
  have hdecs : (k + 1) * (mgRun k S).decs ≤ S.length := by omega
  apply Classical.byContradiction
  intro h0
  have hzero : (mgRun k S).lookup y = 0 := by omega
  have hle : freq y S ≤ (mgRun k S).decs := by omega
  have hmul : (k + 1) * freq y S ≤ (k + 1) * (mgRun k S).decs := Nat.mul_le_mul_left (k + 1) hle
  omega

/-! ### 2. Count-Min Sketch (Cormode–Muthukrishnan, 2005) -/

/-- Exact Count-Min bucket count for hash function `h : Alpha → Fin w` on stream `S`. -/
def cmBucket {Alpha : Type} {w : Nat} (h : Alpha → Fin w) (S : List Alpha) (b : Fin w) : Nat :=
  S.foldl (fun acc a => if h a = b then acc + 1 else acc) 0

/-- Count-Min row estimate for item `x` under hash function `h`. -/
def cmRowEst {Alpha : Type} {w : Nat} (h : Alpha → Fin w) (S : List Alpha) (x : Alpha) : Nat :=
  cmBucket h S (h x)

/-- Count-Min Sketch query: minimum over `d` independent hash rows. -/
def cmQuery {Alpha : Type} {d w : Nat} (hs : Fin d → Alpha → Fin w)
    (S : List Alpha) (x : Alpha) : Nat :=
  (List.finRange d).foldl (fun acc r => min acc (cmRowEst (hs r) S x)) S.length

theorem cmBucket_shift {Alpha : Type} {w : Nat} (h : Alpha → Fin w) (b : Fin w)
    (l : List Alpha) (a : Nat) :
    l.foldl (fun acc y => if h y = b then acc + 1 else acc) a = a + cmBucket h l b := by
  unfold cmBucket
  induction l generalizing a with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons]
    by_cases hy : h y = b
    · simp only [hy, ↓reduceIte]; rw [ih (a + 1), ih 1]; omega
    · simp only [hy, ↓reduceIte]; exact ih a

/-- Every Count-Min row satisfies `freq x S ≤ cmRowEst h S x`. -/
theorem cmRowEst_ge_freq {Alpha : Type} [DecidableEq Alpha] {w : Nat}
    (h : Alpha → Fin w) (S : List Alpha) (x : Alpha) :
    freq x S ≤ cmRowEst h S x := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [freq, cmRowEst, cmBucket, List.foldl_cons]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte]
      rw [cmBucket_shift h (h a) rest 1]
      exact Nat.add_le_add_left ih 1
    · simp only [hax, ↓reduceIte, Nat.zero_add]
      by_cases hh : h a = h x
      · simp only [hh, ↓reduceIte]; rw [cmBucket_shift h (h x) rest 1]
        unfold cmRowEst at ih; omega
      · simp only [hh, ↓reduceIte]; exact ih

theorem freq_le_length {Alpha : Type} [DecidableEq Alpha] (x : Alpha) (S : List Alpha) :
    freq x S ≤ S.length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [freq, List.length_cons]
    split <;> omega

/-- **Count-Min Sketch No-Underestimation Guarantee (2005)**:
    For every stream `S`, hash family `hs`, and query item `x`, `freq x S ≤ cmQuery hs S x`. -/
theorem cm_never_underestimates {Alpha : Type} [DecidableEq Alpha] {d w : Nat}
    (hs : Fin d → Alpha → Fin w) (S : List Alpha) (x : Alpha) :
    freq x S ≤ cmQuery hs S x := by
  unfold cmQuery
  have aux : ∀ (l : List (Fin d)) (acc : Nat), freq x S ≤ acc →
      freq x S ≤ l.foldl (fun a r => min a (cmRowEst (hs r) S x)) acc := by
    intro l; induction l with
    | nil => intro acc hacc; exact hacc
    | cons r rest ih =>
      intro acc hacc; simp only [List.foldl_cons]
      apply ih
      have hr := cmRowEst_ge_freq (hs r) S x
      omega
  exact aux (List.finRange d) S.length (freq_le_length x S)

/-- **Count-Min Sketch Expected-Error Guarantee under 2-Universal Hashing**:
    If `H` is a 2-universal hash family of width `w` (meaning for all `a ≠ x`,
    `w * |{h ∈ H | h a = h x}| ≤ |H|`), then the summed overestimation error
    across all `h ∈ H` satisfies `w * ∑_{h ∈ H} (cmRowEst h S x - freq x S) ≤ |H| * |S|`,
    i.e., `E_{h ∈ H}[cmRowEst h S x - freq x S] ≤ |S| / w`. -/
theorem cm_universal_expected_error {Alpha : Type} [DecidableEq Alpha] {w : Nat}
    (H : List (Alpha → Fin w)) (S : List Alpha) (x : Alpha)
    (huniv : ∀ a : Alpha, a ≠ x →
      w * (H.foldl (fun acc h => if h a = h x then acc + 1 else acc) 0) ≤ H.length) :
    w * (H.foldl (fun acc h => acc + (cmRowEst h S x - freq x S)) 0) ≤ H.length * S.length := by
  have hstep_excess : ∀ (h : Alpha → Fin w) (a : Alpha) (rest : List Alpha),
      cmRowEst h (a :: rest) x - freq x (a :: rest) =
      (if a ≠ x ∧ h a = h x then 1 else 0) + (cmRowEst h rest x - freq x rest) := by
    intro h a rest
    have hge : freq x rest ≤ cmBucket h rest (h x) := cmRowEst_ge_freq h rest x
    simp only [freq, cmRowEst, cmBucket, List.foldl_cons]
    by_cases hax : a = x
    · subst hax
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]
      rw [cmBucket_shift h (h a) rest 1]
      unfold cmBucket at hge ⊢; omega
    · simp only [hax, ↓reduceIte, Nat.zero_add, ne_eq, not_false_eq_true, true_and]
      by_cases hh : h a = h x
      · simp only [hh, ↓reduceIte]; rw [cmBucket_shift h (h x) rest 1]
        unfold cmBucket at hge ⊢; omega
      · simp only [hh, ↓reduceIte]; omega
  have hsum_add : ∀ (l : List (Alpha → Fin w)) (f g : (Alpha → Fin w) → Nat),
      l.foldl (fun acc h => acc + (f h + g h)) 0 =
      l.foldl (fun acc h => acc + f h) 0 + l.foldl (fun acc h => acc + g h) 0 := by
    intro l f g
    have hsh : ∀ (m : List (Alpha → Fin w)) (k : (Alpha → Fin w) → Nat) (a : Nat),
        m.foldl (fun acc h => acc + k h) a = a + m.foldl (fun acc h => acc + k h) 0 := by
      intro m k; induction m with
      | nil => intro a; simp
      | cons z zs ihz =>
        intro a; simp only [List.foldl_cons, Nat.zero_add]
        rw [ihz (a + k z), ihz (k z), Nat.add_assoc]
    induction l with
    | nil => rfl
    | cons z zs ihz =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [hsh zs (fun y => f y + g y), hsh zs f, hsh zs g, ihz]; omega
  induction S with
  | nil =>
    simp only [cmRowEst, cmBucket, freq, List.foldl_nil, Nat.sub_self, Nat.add_zero, List.length_nil, Nat.mul_zero]
    have h0 : ∀ (l : List (Alpha → Fin w)), l.foldl (fun acc _ => acc) 0 = 0 := by
      intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
    rw [h0]; exact Nat.le_refl _
  | cons a rest ih =>
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    have hrew : H.foldl (fun acc h => acc + (cmRowEst h (a :: rest) x - freq x (a :: rest))) 0 =
        H.foldl (fun acc h => acc + (if a ≠ x ∧ h a = h x then 1 else 0)) 0 +
        H.foldl (fun acc h => acc + (cmRowEst h rest x - freq x rest)) 0 := by
      rw [← hsum_add]
      congr 1; funext acc h; rw [hstep_excess h a rest]
    rw [hrew, Nat.mul_add]
    have ha_bound : w * H.foldl (fun acc h => acc + (if a ≠ x ∧ h a = h x then 1 else 0)) 0 ≤ H.length := by
      by_cases hax : a = x
      · subst hax
        have h0 : ∀ (l : List (Alpha → Fin w)),
            l.foldl (fun acc h => acc + (if a ≠ a ∧ h a = h a then 1 else 0)) 0 = 0 := by
          intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
        rw [h0]; simp
      · have hrew2 : H.foldl (fun acc h => acc + (if a ≠ x ∧ h a = h x then 1 else 0)) 0 =
            H.foldl (fun acc h => if h a = h x then acc + 1 else acc) 0 := by
          congr 1; funext acc h
          by_cases hh : h a = h x <;> simp [hax, hh]
        rw [hrew2]; exact huniv a hax
    omega

#print axioms misra_gries_invariant
#print axioms misra_gries_heavy_hitter_found
#print axioms cm_never_underestimates
#print axioms cm_universal_expected_error

end ComplexityTheory.StreamingHeavyHitters
