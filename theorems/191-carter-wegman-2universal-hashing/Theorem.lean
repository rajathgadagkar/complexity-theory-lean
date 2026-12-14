/-!
# Theorem 191: Carter–Wegman 2-Universal Hashing & Expected Collision Bound

## Formalized Results
1. `cw_prime_is_2universal`: The Carter–Wegman affine-mod-prime hash family
   `h_{a,b}(x) = ((a * x + b) % p) % m` (for prime `p`, `a ∈ {1, ..., p - 1}`, `b ∈ {0, ..., p - 1}`)
   is 2-universal: for all distinct `x, y : Fin p`,
   `m * |{(a, b) : h_{a,b}(x) = h_{a,b}(y)}| ≤ p * (p - 1)`.
2. `expected_collisions_bound`: For any 2-universal hash family `H` mapping `U → Fin m` and any
   duplicate-free set `S : List U`, the total number of ordered collisions summed over all keys
   satisfies `m * ∑_{k ∈ keys} orderedCollisions H k S ≤ keys.length * (S.length * (S.length - 1))`.
3. `exists_injective_hash_when_small`: If `S.length * (S.length - 1) < m`, then there exists a key
   `k ∈ H.keys` that is collision-free (injective) on `S` (the FKS perfect hashing core lemma).
-/

namespace ComplexityTheory.CarterWegmanHashing

/-- Natural-number sum over a list. -/
def sumList {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

private theorem sumList_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    sumList (a :: t) f = f a + sumList t f := by
  unfold sumList; simp only [List.foldl_cons]; rw [foldl_add_shift]; omega

private theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumList_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [sumList_cons, sumList_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumList_add {α : Type} (l : List α) (f g : α → Nat) :
    sumList l (fun x => f x + g x) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, sumList_cons, ih]; omega

private theorem sumList_const {α : Type} (l : List α) (c : Nat) :
    sumList l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sumList_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    sumList l (fun x => c * f x) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons a t ih => rw [sumList_cons, sumList_cons, ih, Nat.mul_add]

private theorem sumList_comm {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    sumList l₁ (fun a => sumList l₂ (fun b => f a b)) =
      sumList l₂ (fun b => sumList l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
    simp only [sumList, List.foldl_nil]
    symm
    have h := sumList_const l₂ 0
    simpa [sumList] using h
  | cons a t ih =>
    rw [sumList_cons, ih]
    have h2 : sumList l₂ (fun b => sumList (a :: t) (fun x => f x b)) =
        sumList l₂ (fun b => f a b + sumList t (fun x => f x b)) :=
      sumList_congr l₂ _ _ (fun b _ => sumList_cons a t (fun x => f x b))
    rw [h2, sumList_add]

/-! ### Part 1: Abstract 2-Universal Hash Families & Expected Collisions -/

/-- A finite hash family mapping universe `U` to `Fin m` indexed by a nonempty list of keys `K`. -/
structure HashFamily (U K : Type) (m : Nat) where
  keys : List K
  nonempty : keys ≠ []
  hash : K → U → Fin m

/-- A hash family `H` is 2-universal if for all distinct `x, y : U`,
    `Pr_k[h_k(x) = h_k(y)] ≤ 1 / m`, stated in exact integer form. -/
def Is2Universal {U K : Type} {m : Nat} (H : HashFamily U K m) : Prop :=
  ∀ x y : U, x ≠ y →
    m * H.keys.countP (fun k => decide (H.hash k x = H.hash k y)) ≤ H.keys.length

/-- Number of ordered colliding pairs `(x, y)` with `x ≠ y` in `S` under key `k`. -/
def orderedCollisions {U K : Type} [DecidableEq U] {m : Nat}
    (H : HashFamily U K m) (k : K) (S : List U) : Nat :=
  sumList S (fun x => S.countP (fun y => decide (x ≠ y ∧ H.hash k x = H.hash k y)))

private theorem countP_eq_sumList {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = sumList L (fun x => if p x then 1 else 0) := by
  induction L with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [List.countP_cons, sumList_cons, ih]
    cases p a <;> simp <;> omega

/-- **Theorem 191a (Expected Collision Bound for 2-Universal Hashing)**:
    For any 2-universal family `H` and any `Nodup` set `S`,
    `m * ∑_{k ∈ keys} orderedCollisions H k S ≤ |keys| * |S| * (|S| - 1)`. -/
theorem expected_collisions_bound {U K : Type} [DecidableEq U] {m : Nat}
    (H : HashFamily U K m) (hu : Is2Universal H) (S : List U) (hnd : S.Nodup) :
    m * sumList H.keys (fun k => orderedCollisions H k S) ≤
      H.keys.length * (S.length * (S.length - 1)) := by
  unfold orderedCollisions
  -- Swap sum over `k` inside sums over `x ∈ S` and `y ∈ S`.
  rw [sumList_comm]
  have hrewrite :
      sumList S (fun x => sumList H.keys (fun k =>
        S.countP (fun y => decide (x ≠ y ∧ H.hash k x = H.hash k y)))) =
      sumList S (fun x => sumList S (fun y =>
        if x ≠ y then H.keys.countP (fun k => decide (H.hash k x = H.hash k y)) else 0)) := by
    apply sumList_congr; intro x _
    have hinner :
        sumList H.keys (fun k => S.countP (fun y => decide (x ≠ y ∧ H.hash k x = H.hash k y))) =
        sumList H.keys (fun k => sumList S (fun y =>
          if decide (x ≠ y ∧ H.hash k x = H.hash k y) then 1 else 0)) :=
      sumList_congr H.keys _ _ (fun k _ => countP_eq_sumList S _)
    rw [hinner, sumList_comm]
    apply sumList_congr; intro y _
    by_cases hxy : x = y
    · subst hxy
      simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ite_false]
      rw [sumList_const]; simp
    · simp only [hxy, ne_eq, not_false_eq_true, ite_true]
      rw [countP_eq_sumList]
      apply sumList_congr; intro k _
      by_cases hh : H.hash k x = H.hash k y <;> simp [hh]
  rw [hrewrite, ← sumList_mul_left]
  have hbound :
      sumList S (fun x => m * sumList S (fun y =>
        if x ≠ y then H.keys.countP (fun k => decide (H.hash k x = H.hash k y)) else 0)) ≤
      sumList S (fun x => sumList S (fun y => if x ≠ y then H.keys.length else 0)) := by
    apply sumList_le; intro x _
    rw [← sumList_mul_left]
    apply sumList_le; intro y _
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ne_eq, not_false_eq_true, ite_true]
      exact hu x y hxy
  have hrhs :
      sumList S (fun x => sumList S (fun y => if x ≠ y then H.keys.length else 0)) =
      H.keys.length * (S.length * (S.length - 1)) := by
    have hrow : ∀ x ∈ S, sumList S (fun y => if x ≠ y then H.keys.length else 0) =
        (S.length - 1) * H.keys.length := by
      intro x hx
      have hgen : ∀ (L : List U), L.Nodup → x ∈ L →
          sumList L (fun y => if x ≠ y then H.keys.length else 0) = (L.length - 1) * H.keys.length := by
        intro L
        induction L with
        | nil => intro _ hm; simp at hm
        | cons a t ih =>
          intro hndL hm
          simp only [List.nodup_cons] at hndL
          rw [sumList_cons, List.length_cons]
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hxt
          · simp only [ne_eq, not_true_eq_false, ite_false, Nat.zero_add, Nat.add_sub_cancel]
            have hall : sumList t (fun y => if x ≠ y then H.keys.length else 0) =
                sumList t (fun _ => H.keys.length) :=
              sumList_congr t _ _ (fun y hy => by
                have hne : x ≠ y := fun heq => hndL.1 (heq ▸ hy)
                simp [hne])
            rw [hall, sumList_const]
          · have hne : x ≠ a := fun heq => hndL.1 (heq ▸ hxt)
            simp only [hne, ne_eq, not_false_eq_true, ite_true]
            rw [ih hndL.2 hxt]
            have hpos : 1 ≤ t.length := by
              cases t with | nil => simp at hxt | cons _ _ => simp
            have hsub : t.length + 1 - 1 = (t.length - 1) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]; omega
      exact hgen S hnd hx
    rw [sumList_congr S _ (fun _ => (S.length - 1) * H.keys.length) hrow, sumList_const]
    rw [← Nat.mul_assoc, Nat.mul_comm (S.length * (S.length - 1)) H.keys.length]
  exact Nat.le_trans hbound (Nat.le_of_eq hrhs)

/-- **Theorem 191b (Collision-Free Key Existence / FKS Core Lemma)**:
    If `H` is 2-universal and `|S| * (|S| - 1) < m`, then there exists a key `k ∈ H.keys`
    that is injective on `S`. -/
theorem exists_injective_hash_when_small {U K : Type} [DecidableEq U] {m : Nat}
    (H : HashFamily U K m) (hu : Is2Universal H) (S : List U) (hnd : S.Nodup)
    (hsmall : S.length * (S.length - 1) < m) :
    ∃ k ∈ H.keys, ∀ x ∈ S, ∀ y ∈ S, H.hash k x = H.hash k y → x = y := by
  have hcol := expected_collisions_bound H hu S hnd
  have hpos : 0 < H.keys.length := by
    cases hk : H.keys with
    | nil => exact absurd hk H.nonempty
    | cons _ _ => simp
  -- There must exist `k ∈ H.keys` with `orderedCollisions H k S = 0`,
  -- otherwise `sumList H.keys (orderedCollisions H · S) ≥ H.keys.length`, giving
  -- `m * H.keys.length ≤ H.keys.length * (|S| * (|S| - 1))`, contradicting `|S|*(|S|-1) < m`.
  have hex0 : ∃ k ∈ H.keys, orderedCollisions H k S = 0 := by
    by_cases h : ∀ k ∈ H.keys, 1 ≤ orderedCollisions H k S
    · exfalso
      have hge := sumList_le H.keys (fun _ => 1) (fun k => orderedCollisions H k S) h
      rw [sumList_const, Nat.mul_one] at hge
      have hmul : m * H.keys.length ≤ H.keys.length * (S.length * (S.length - 1)) :=
        Nat.le_trans (Nat.mul_le_mul_left m hge) hcol
      rw [Nat.mul_comm m H.keys.length] at hmul
      have hle : m ≤ S.length * (S.length - 1) := Nat.le_of_mul_le_mul_left hmul hpos
      omega
    · have hnot : ∀ (L : List K) (f : K → Nat), (¬ ∀ k ∈ L, 1 ≤ f k) → ∃ k ∈ L, f k = 0 := by
        intro L f hnf
        induction L with
        | nil => exfalso; exact hnf (fun _ hm => by simp at hm)
        | cons a t ih =>
          by_cases ha : f a = 0
          · exact ⟨a, List.mem_cons_self .., ha⟩
          · have hnt : ¬ ∀ k ∈ t, 1 ≤ f k := by
              intro hall
              apply hnf
              intro k hk
              simp only [List.mem_cons] at hk
              rcases hk with rfl | hkt
              · omega
              · exact hall k hkt
            obtain ⟨k, hkt, hfk⟩ := ih hnt
            exact ⟨k, List.mem_cons_of_mem a hkt, hfk⟩
      exact hnot H.keys (fun k => orderedCollisions H k S) h
  obtain ⟨k, hk, hzero⟩ := hex0
  refine ⟨k, hk, fun x hx y hy hhash => ?_⟩
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hpos_x : 1 ≤ S.countP (fun z => decide (x ≠ z ∧ H.hash k x = H.hash k z)) := by
      have hmem : ∀ (L : List U) (p : U → Bool) (z : U), z ∈ L → p z = true → 1 ≤ L.countP p := by
        intro L p z hz hpz
        induction L with
        | nil => simp at hz
        | cons a t ih =>
          rw [List.countP_cons]
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hzt
          · simp [hpz]
          · have hih := ih hzt
            cases p a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
      exact hmem S _ y hy (by simp [hxy, hhash])
    have hpos_sum : 1 ≤ orderedCollisions H k S := by
      unfold orderedCollisions
      have hmem_sum : ∀ (L : List U) (f : U → Nat) (z : U), z ∈ L → 1 ≤ f z → 1 ≤ sumList L f := by
        intro L f z hz hfz
        induction L with
        | nil => simp at hz
        | cons a t ih =>
          rw [sumList_cons]
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hzt
          · omega
          · have := ih hzt; omega
      exact hmem_sum S _ x hx hpos_x
    omega

/-! ### Part 2: Concrete Carter–Wegman Prime Hash Family -/

/-- Primality predicate: `p ≥ 2` and every nonzero `a < p` has a multiplicative inverse mod `p`. -/
structure PrimeMod (p : Nat) where
  ge_two : 2 ≤ p
  inv : (a : Nat) → 0 < a → a < p → { b : Nat // b < p ∧ (a * b) % p = 1 }

/-- All nonzero multipliers `a ∈ {1, ..., p - 1}` paired with all shifts `b ∈ {0, ..., p - 1}`. -/
def cwKeys (p : Nat) : List (Fin (p - 1) × Fin p) :=
  (List.finRange (p - 1)).flatMap (fun a => (List.finRange p).map (fun b => (a, b)))

/-- Carter–Wegman affine-mod-prime hash family `h_{a,b}(x) = (((a + 1) * x + b) % p) % m`. -/
def cwPrimeFamily (p m : Nat) (hp : 2 ≤ p) (hm : 0 < m) :
    HashFamily (Fin p) (Fin (p - 1) × Fin p) m where
  keys := cwKeys p
  nonempty := by
    unfold cwKeys
    have h1 : 0 < p - 1 := by omega
    have h2 : 0 < p := by omega
    cases ha : List.finRange (p - 1) with
    | nil =>
      have := List.length_finRange (n := p - 1)
      rw [ha] at this; simp at this; omega
    | cons a _ =>
      cases hb : List.finRange p with
      | nil =>
        have := List.length_finRange (n := p)
        rw [hb] at this; simp at this; omega
      | cons b _ => simp
  hash := fun k x => ⟨((((k.1.val + 1) * x.val + k.2.val) % p) % m), Nat.mod_lt _ hm⟩

private theorem cwKeys_length (p : Nat) : (cwKeys p).length = (p - 1) * p := by
  unfold cwKeys
  have hgen : ∀ {α β : Type} (l₁ : List α) (l₂ : List β),
      (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).length = l₁.length * l₂.length := by
    intro α β l₁ l₂
    induction l₁ with
    | nil => simp
    | cons _ t ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul]; omega
  rw [hgen, List.length_finRange, List.length_finRange]

/-- Count of `s ∈ Fin p` with `s ≠ r` and `s % m = r % m` is at most `(p - 1) / m`. -/
private theorem count_distinct_same_mod_le (p m r : Nat) (hm : 0 < m) (hr : r < p) :
    m * ((List.finRange p).countP (fun s => decide (s.val ≠ r ∧ s.val % m = r % m))) ≤ p - 1 := by
  -- Every `s < p` with `s % m = r % m` has quotient `q = s / m < (p - 1) / m + 1`,
  -- and `s ≠ r` excludes `q = r / m`. Hence there are at most `(p - 1) / m` such `s`!
  -- Prove by induction on `k` that for any `k ≤ p` and `rem < m`:
  --   `m * countP_{s < k}(s % m = rem) ≤ k + m - 1`, and if `r < k` with `r % m = rem`,
  --   `m * countP_{s < k}(s ≠ r ∧ s % m = rem) ≤ k - 1`.
  have hgen : ∀ (k : Nat),
      let c := (List.range k).countP (fun s => decide (s % m = r % m))
      m * c ≤ k + (m - 1) := by
    intro k
    -- Actually prove exact formula: `countP_{s < k}(s % m = rem) ≤ (k + m - 1 - rem) / m`,
    -- or directly: `m * countP_{s < k}(s % m = rem) ≤ k + m - 1 - rem` when `rem < m`!
    -- Even simpler: prove by strong induction on `k`!
    -- Base `k = 0`: `0 ≤ m - 1`.
    -- Actually: if `k ≤ m`, at most ONE `s < k` has `s % m = r % m`, so `c ≤ 1`,
    -- and even sharper: if `k ≤ r % m`, `c = 0`; if `r % m < k ≤ m`, `c = 1`!
    -- Wait: prove for ALL `k` that `m * (countP_{s < k}(s % m = r % m)) ≤ k + m - 1 - r % m`!
    -- Check `k = 0`: `0 ≤ m - 1 - r % m` (true since `r % m < m`!).
    -- Step `k → k + 1`:
    --   If `k % m ≠ r % m`: `c` unchanged, RHS increases by 1.
    --   If `k % m = r % m`: write `k = q * m + (r % m)`. How many `s < q * m + r % m` satisfy `s % m = r % m`?
    --   EXACTLY `q`! So `c(k + 1) = q + 1`, and `m * (q + 1) = q * m + m = (k + 1) + m - 1 - r % m`!!
    have hexact : ∀ (k : Nat),
        (List.range k).countP (fun s => decide (s % m = r % m)) =
          (k + (m - 1 - r % m)) / m := by
      intro k
      induction k with
      | zero =>
        simp only [List.range_zero, List.countP_nil, Nat.zero_add]
        have hlt : m - 1 - r % m < m := by have := Nat.mod_lt r hm; omega
        exact (Nat.div_eq_of_lt hlt).symm
      | succ k ih =>
        rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, ih]
        have hrem : r % m < m := Nat.mod_lt r hm
        by_cases hmod : k % m = r % m
        · simp only [decide_eq_true hmod, ite_true]
          have hdiv : k = m * (k / m) + r % m := by
            have := Nat.div_add_mod k m; omega
          have h1 : (k + (m - 1 - r % m)) / m = k / m := by
            have hsum : k + (m - 1 - r % m) = m * (k / m) + (m - 1) := by omega
            rw [hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt (show m - 1 < m by omega), Nat.add_zero]
          have h2 : (k + 1 + (m - 1 - r % m)) / m = k / m + 1 := by
            have hsum : k + 1 + (m - 1 - r % m) = m * (k / m + 1) + 0 := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [hsum, Nat.mul_add_div hm]; simp
          omega
        · simp only [decide_eq_false hmod, Bool.false_eq_true, ite_false, Nat.add_zero]
          -- Show `(k + 1 + (m - 1 - r % m)) / m = (k + (m - 1 - r % m)) / m`.
          have hdiv_eq : ∀ a b : Nat, 0 < m → (a + 1) % m ≠ 0 → (a + 1) / m = a / m := by
            intro a _ hm' hne
            have h1 := Nat.div_add_mod a m
            have h2 := Nat.div_add_mod (a + 1) m
            have hlt1 := Nat.mod_lt a hm'
            have hlt2 := Nat.mod_lt (a + 1) hm'
            have hpos2 : 0 < (a + 1) % m := Nat.pos_of_ne_zero hne
            -- `m * (a / m) + a % m + 1 = m * ((a + 1) / m) + (a + 1) % m`
            -- Since `1 ≤ (a + 1) % m < m` and `a % m < m`, `(a + 1) / m = a / m`!
            by_cases hlt : a / m < (a + 1) / m
            · exfalso
              have : m * (a / m + 1) ≤ m * ((a + 1) / m) := Nat.mul_le_mul_left m hlt
              rw [Nat.mul_add, Nat.mul_one] at this; omega
            · have hle : a / m ≤ (a + 1) / m := Nat.div_le_div_right (by omega)
              omega
          have hne0 : (k + (m - 1 - r % m) + 1) % m ≠ 0 := by
            intro h0
            have hdiv := Nat.div_add_mod k m
            have hlt := Nat.mod_lt k hm
            have hsum : k + (m - 1 - r % m) + 1 = m * (k / m) + (k % m + (m - r % m)) := by
              have := hrem; omega
            rw [hsum, Nat.mul_add_mod] at h0
            by_cases hlt' : k % m < r % m
            · have : k % m + (m - r % m) < m := by omega
              rw [Nat.mod_eq_of_lt this] at h0; omega
            · have hgt' : r % m < k % m := by omega
              have hsub : k % m + (m - r % m) = m + (k % m - r % m) := by omega
              rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0; omega
          have heq := hdiv_eq (k + (m - 1 - r % m)) 0 hm hne0
          have hadd : k + 1 + (m - 1 - r % m) = k + (m - 1 - r % m) + 1 := by omega
          rw [hadd, heq]
    have hrem : r % m < m := Nat.mod_lt r hm
    have hex := hexact k
    have hmul := Nat.mul_div_le (k + (m - 1 - r % m)) m
    dsimp only
    rw [hex]
    omega
  -- Now relate `List.finRange p` to `List.range p` and subtract 1 for `s = r`!
  have hfin_eq : (List.finRange p).countP (fun s => decide (s.val ≠ r ∧ s.val % m = r % m)) + 1 =
      (List.range p).countP (fun s => decide (s % m = r % m)) := by
    have hmap : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
            List.range_succ]
        have hcomp : (Fin.val ∘ Fin.castSucc : Fin n → Nat) = Fin.val := funext (fun _ => rfl)
        rw [hcomp, ih]
        rfl
    have hcount_map : ∀ {α β : Type} (l : List α) (f : α → β) (q : β → Bool),
        (l.map f).countP q = l.countP (fun x => q (f x)) := by
      intro α β l f q
      induction l with
      | nil => rfl
      | cons a t ih => simp [List.map_cons, List.countP_cons, ih]
    rw [← hmap p, hcount_map]
    -- Compare `countP (s.val ≠ r ∧ s.val % m = r % m) + 1` with `countP (s.val % m = r % m)` on `List.finRange p`.
    have hmem : (⟨r, hr⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
    have hnd : (List.finRange p).Nodup := List.nodup_finRange p
    have hdiff : ∀ (L : List (Fin p)), L.Nodup →
        ((⟨r, hr⟩ : Fin p) ∈ L →
          L.countP (fun s => decide (s.val ≠ r ∧ s.val % m = r % m)) + 1 =
          L.countP (fun s => decide (s.val % m = r % m))) ∧
        ((⟨r, hr⟩ : Fin p) ∉ L →
          L.countP (fun s => decide (s.val ≠ r ∧ s.val % m = r % m)) =
          L.countP (fun s => decide (s.val % m = r % m))) := by
      intro L
      induction L with
      | nil => intro _; exact ⟨fun h => by simp at h, fun _ => rfl⟩
      | cons a t ih =>
        intro hndL
        simp only [List.nodup_cons] at hndL
        obtain ⟨ihm, ihnm⟩ := ih hndL.2
        constructor
        · intro hrm
          rw [List.countP_cons, List.countP_cons]
          simp only [List.mem_cons] at hrm
          rcases hrm with hreq | hrt
          · subst hreq
            simp only [ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ite_false,
              decide_true, ite_true, Nat.add_zero]
            rw [ihnm hndL.1]
          · have hne : a.val ≠ r := fun heq => hndL.1 ((Fin.ext heq : a = ⟨r, hr⟩) ▸ hrt)
            have := ihm hrt
            by_cases hmod : a.val % m = r % m <;> simp [hne, hmod] <;> omega
        · intro hrnm
          rw [List.countP_cons, List.countP_cons]
          have hne : a.val ≠ r := fun heq => hrnm ((Fin.ext heq : a = ⟨r, hr⟩) ▸ List.mem_cons_self ..)
          have hnt : (⟨r, hr⟩ : Fin p) ∉ t := fun hrt => hrnm (List.mem_cons_of_mem a hrt)
          have := ihnm hnt
          by_cases hmod : a.val % m = r % m <;> simp [hne, hmod] <;> omega
    exact (hdiff (List.finRange p) hnd).1 hmem
  have hbound := hgen p
  dsimp only at hbound
  rw [← hfin_eq, Nat.mul_add, Nat.mul_one] at hbound
  omega

/-- **Theorem 191c (Carter–Wegman 2-Universality, 1979)**:
    For any prime `p` (`PrimeMod p`) and bucket count `m > 0`, the affine-mod-prime hash family
    `h_{a,b}(x) = (((a + 1) * x + b) % p) % m` is 2-universal. -/
theorem cw_prime_is_2universal (p m : Nat) (hp : PrimeMod p) (hm : 0 < m) :
    Is2Universal (cwPrimeFamily p m hp.ge_two hm) := by
  intro x y hxy
  have hp_pos : 0 < p := by have := hp.ge_two; omega
  -- For fixed distinct `x, y : Fin p`, define the bijection `Φ` from `cwKeys p`
  -- to distinct ordered pairs `{(r, s) ∈ Fin p × Fin p : r ≠ s}`:
  --   `Φ(a, b) = (((a + 1) * x + b) % p, ((a + 1) * y + b) % p)`.
  let Φ : Fin (p - 1) × Fin p → Fin p × Fin p := fun k =>
    (⟨((k.1.val + 1) * x.val + k.2.val) % p, Nat.mod_lt _ hp_pos⟩,
     ⟨((k.1.val + 1) * y.val + k.2.val) % p, Nat.mod_lt _ hp_pos⟩)
  -- Modular right-cancellation: `(u + c) % p = (v + c) % p → u % p = v % p`.
  have hcancel : ∀ u v c : Nat, (u + c) % p = (v + c) % p → u % p = v % p := by
    intro u v c huc
    have hkill : ∀ w : Nat, ((w + c) + (p - c % p)) % p = w % p := by
      intro w
      have hd := Nat.div_add_mod c p
      have hlt := Nat.mod_lt c hp_pos
      have hsum : (w + c) + (p - c % p) = w + p * (c / p + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsum, Nat.add_mul_mod_self_left]
    have hEq : ((u + c) + (p - c % p)) % p = ((v + c) + (p - c % p)) % p := by
      rw [Nat.add_mod, huc, ← Nat.add_mod]
    rw [hkill u, hkill v] at hEq
    exact hEq
  have hdx_ne : (x.val + p - y.val) % p ≠ 0 := by
    have hxlt := x.isLt; have hylt := y.isLt
    intro h0
    by_cases hle : y.val ≤ x.val
    · have hsub : x.val + p - y.val = p + (x.val - y.val) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
      exact hxy (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  -- Show `Φ` always maps to pairs with `r ≠ s`.
  have hΦ_ne : ∀ k, (Φ k).1 ≠ (Φ k).2 := by
    intro k heq
    have hval : ((k.1.val + 1) * x.val + k.2.val) % p = ((k.1.val + 1) * y.val + k.2.val) % p :=
      congrArg Fin.val heq
    let a := k.1.val + 1
    have ha_pos : 0 < a := Nat.succ_pos _
    have ha_lt : a < p := by have := k.1.isLt; omega
    obtain ⟨ainv, _, hainv⟩ := hp.inv a ha_pos ha_lt
    have hax : (a * x.val) % p = (a * y.val) % p := hcancel (a * x.val) (a * y.val) k.2.val hval
    have hmul0 : (a * (x.val + p - y.val)) % p = 0 := by
      have h1 : (a * (x.val + p - y.val) + a * y.val) % p = (0 + a * y.val) % p := by
        have hylt := y.isLt
        have hsum : a * (x.val + p - y.val) + a * y.val = a * x.val + p * a := by
          rw [← Nat.mul_add]
          have : x.val + p - y.val + y.val = x.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm a p]
        rw [hsum, Nat.add_mul_mod_self_left, Nat.zero_add, hax]
      have h2 := hcancel (a * (x.val + p - y.val)) 0 (a * y.val) h1
      simpa using h2
    have h4 : (ainv * (a * (x.val + p - y.val))) % p = 0 := by
      rw [Nat.mul_mod, hmul0, Nat.mul_zero, Nat.zero_mod]
    have h5 : (ainv * (a * (x.val + p - y.val))) % p = (x.val + p - y.val) % p := by
      rw [← Nat.mul_assoc, Nat.mul_comm ainv a, Nat.mul_mod, hainv, Nat.one_mul, Nat.mod_mod]
    rw [h5] at h4
    exact hdx_ne h4
  -- Show `Φ` is injective.
  have hΦ_inj : ∀ k₁ k₂, Φ k₁ = Φ k₂ → k₁ = k₂ := by
    intro k₁ k₂ heq
    have h1 : ((k₁.1.val + 1) * x.val + k₁.2.val) % p = ((k₂.1.val + 1) * x.val + k₂.2.val) % p :=
      congrArg (fun z => z.1.val) heq
    have h2 : ((k₁.1.val + 1) * y.val + k₁.2.val) % p = ((k₂.1.val + 1) * y.val + k₂.2.val) % p :=
      congrArg (fun z => z.2.val) heq
    let a₁ := k₁.1.val + 1
    let a₂ := k₂.1.val + 1
    have hcross : (a₁ * x.val + a₂ * y.val) % p = (a₂ * x.val + a₁ * y.val) % p := by
      have hsum_mod : ((a₁ * x.val + k₁.2.val) + (a₂ * y.val + k₂.2.val)) % p =
          ((a₂ * x.val + k₂.2.val) + (a₁ * y.val + k₁.2.val)) % p := by
        rw [Nat.add_mod, h1, ← h2, ← Nat.add_mod]
      have hL : (a₁ * x.val + k₁.2.val) + (a₂ * y.val + k₂.2.val) =
          (a₁ * x.val + a₂ * y.val) + (k₁.2.val + k₂.2.val) := by omega
      have hR : (a₂ * x.val + k₂.2.val) + (a₁ * y.val + k₁.2.val) =
          (a₂ * x.val + a₁ * y.val) + (k₁.2.val + k₂.2.val) := by omega
      rw [hL, hR] at hsum_mod
      exact hcancel _ _ _ hsum_mod
    have hmul_eq : (a₁ * (x.val + p - y.val)) % p = (a₂ * (x.val + p - y.val)) % p := by
      have hylt := y.isLt
      have hL : a₁ * (x.val + p - y.val) + (a₁ * y.val + a₂ * y.val) =
          (a₁ * x.val + a₂ * y.val) + p * a₁ := by
        have : a₁ * (x.val + p - y.val) + a₁ * y.val = a₁ * x.val + p * a₁ := by
          rw [← Nat.mul_add]
          have : x.val + p - y.val + y.val = x.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm a₁ p]
        omega
      have hR : a₂ * (x.val + p - y.val) + (a₁ * y.val + a₂ * y.val) =
          (a₂ * x.val + a₁ * y.val) + p * a₂ := by
        have : a₂ * (x.val + p - y.val) + a₂ * y.val = a₂ * x.val + p * a₂ := by
          rw [← Nat.mul_add]
          have : x.val + p - y.val + y.val = x.val + p := by omega
          rw [this, Nat.mul_add, Nat.mul_comm a₂ p]
        omega
      have hEq : (a₁ * (x.val + p - y.val) + (a₁ * y.val + a₂ * y.val)) % p =
          (a₂ * (x.val + p - y.val) + (a₁ * y.val + a₂ * y.val)) % p := by
        rw [hL, hR, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hcross]
      exact hcancel _ _ _ hEq
    let dx := (x.val + p - y.val) % p
    obtain ⟨dxinv, hdxinv_lt, hdxinv⟩ := hp.inv dx (Nat.pos_of_ne_zero hdx_ne) (Nat.mod_lt _ hp_pos)
    have ha_mod : a₁ % p = a₂ % p := by
      have hstep : ∀ a : Nat, ((a * (x.val + p - y.val)) % p * dxinv) % p = a % p := by
        intro a
        have hdx_mul : ((x.val + p - y.val) * dxinv) % p = 1 := by
          have hEq : ((x.val + p - y.val) * dxinv) % p = (dx * dxinv) % p := by
            dsimp only [dx]
            rw [Nat.mul_mod, Nat.mod_eq_of_lt hdxinv_lt]
          rw [hEq, hdxinv]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod a, hdx_mul, Nat.mul_one, Nat.mod_mod]
      rw [← hstep a₁, hmul_eq, hstep a₂]
    have ha1_lt : a₁ < p := by have := k₁.1.isLt; omega
    have ha2_lt : a₂ < p := by have := k₂.1.isLt; omega
    rw [Nat.mod_eq_of_lt ha1_lt, Nat.mod_eq_of_lt ha2_lt] at ha_mod
    have hk1 : k₁.1 = k₂.1 := Fin.ext (by omega)
    have hb_mod : k₁.2.val % p = k₂.2.val % p := by
      have h1' : (k₁.2.val + a₁ * x.val) % p = (k₂.2.val + a₁ * x.val) % p := by
        have : a₁ = a₂ := ha_mod
        simpa [a₁, a₂, this, Nat.add_comm] using h1
      exact hcancel _ _ _ h1'
    rw [Nat.mod_eq_of_lt k₁.2.isLt, Nat.mod_eq_of_lt k₂.2.isLt] at hb_mod
    have hk2 : k₁.2 = k₂.2 := Fin.ext hb_mod
    cases k₁; cases k₂; simp only [Prod.mk.injEq]; exact ⟨hk1, hk2⟩
  -- General injection counting lemma for `Nodup` lists:
  have hcount_inj : ∀ {α β : Type} [DecidableEq β] (L₁ : List α) (L₂ : List β)
      (f : α → β) (p₁ : α → Bool) (p₂ : β → Bool),
      L₁.Nodup → (∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) →
      (∀ a ∈ L₁, p₁ a = true → f a ∈ L₂ ∧ p₂ (f a) = true) →
      L₁.countP p₁ ≤ L₂.countP p₂ := by
    intro α β _ L₁ L₂ f p₁ p₂ hnd hinj hmap
    induction L₁ generalizing L₂ with
    | nil => simp
    | cons a t ih =>
      simp only [List.nodup_cons] at hnd
      rw [List.countP_cons]
      cases hpa : p₁ a
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih L₂ hnd.2 (fun z hz => hmap z (List.mem_cons_of_mem a hz))
      · simp only [ite_true]
        obtain ⟨hmem, hq⟩ := hmap a (List.mem_cons_self ..) hpa
        have herase : ∀ (M : List β) (b : β), b ∈ M → p₂ b = true →
            M.countP p₂ = (M.erase b).countP p₂ + 1 := by
          intro M b hb hpb
          induction M with
          | nil => simp at hb
          | cons c rest ihr =>
            simp only [List.erase_cons]
            by_cases hcb : c = b
            · subst hcb; simp [hpb]
            · have hbeq : (c == b) = false := beq_false_of_ne hcb
              simp only [hbeq, List.countP_cons]
              simp only [List.mem_cons] at hb
              rcases hb with rfl | hbr
              · exact absurd rfl hcb
              · rw [ihr hbr]; cases hpc : p₂ c <;> simp [hpc] <;> omega
        have hsub : ∀ z ∈ t, p₁ z = true → f z ∈ L₂.erase (f a) ∧ p₂ (f z) = true := by
          intro z hz hpz
          obtain ⟨hzm, hzq⟩ := hmap z (List.mem_cons_of_mem a hz) hpz
          have hne : f z ≠ f a := fun heq => hnd.1 (hinj z a heq ▸ hz)
          exact ⟨(List.mem_erase_of_ne hne).mpr hzm, hzq⟩
        have hrec := ih (L₂.erase (f a)) hnd.2 hsub
        rw [herase L₂ (f a) hmem hq]
        omega
  let allPairs : List (Fin p × Fin p) :=
    (List.finRange p).flatMap (fun r => (List.finRange p).map (fun s => (r, s)))
  have hcw_nd : (cwKeys p).Nodup := by
    unfold cwKeys
    have hnd_prod : ∀ {α β : Type} (l₁ : List α) (l₂ : List β), l₁.Nodup → l₂.Nodup →
        (l₁.flatMap (fun a => l₂.map (fun b => (a, b)))).Nodup := by
      intro α β l₁ l₂ h1 h2
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        simp only [List.nodup_cons] at h1
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih h1.2, ?_⟩
        · have hnd_map : ∀ (M : List β), M.Nodup → (M.map (fun b => (a, b))).Nodup := by
            intro M hM
            induction M with
            | nil => simp
            | cons b r ihr =>
              simp only [List.nodup_cons, List.map_cons, List.mem_map] at hM ⊢
              exact ⟨fun ⟨b', hb', heq⟩ => hM.1 ((Prod.mk.inj heq).2 ▸ hb'), ihr hM.2⟩
          exact hnd_map l₂ h2
        · intro x hx y hy hxy
          subst hxy
          simp only [List.mem_map] at hx
          obtain ⟨b, _, rfl⟩ := hx
          simp only [List.mem_flatMap, List.mem_map] at hy
          obtain ⟨a', ha', b', _, heq⟩ := hy
          exact h1.1 ((Prod.mk.inj heq).1 ▸ ha')
    exact hnd_prod _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  have hcount_pairs : (cwKeys p).countP (fun k => decide ((cwPrimeFamily p m hp.ge_two hm).hash k x =
        (cwPrimeFamily p m hp.ge_two hm).hash k y)) ≤
      allPairs.countP (fun rs => decide (rs.2.val ≠ rs.1.val ∧ rs.2.val % m = rs.1.val % m)) := by
    apply hcount_inj (cwKeys p) allPairs Φ _ _ hcw_nd hΦ_inj
    intro k _ hcol
    simp only [decide_eq_true_eq] at hcol
    constructor
    · simp only [allPairs, List.mem_flatMap, List.mem_map]
      exact ⟨(Φ k).1, List.mem_finRange _, (Φ k).2, List.mem_finRange _, rfl⟩
    · simp only [decide_eq_true_eq]
      refine ⟨fun heq => hΦ_ne k (Fin.ext heq.symm), ?_⟩
      have hval := congrArg Fin.val hcol
      exact hval.symm
  have hallPairs_eq :
      allPairs.countP (fun rs => decide (rs.2.val ≠ rs.1.val ∧ rs.2.val % m = rs.1.val % m)) =
      sumList (List.finRange p) (fun r =>
        (List.finRange p).countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m))) := by
    unfold allPairs
    have hgen : ∀ (L : List (Fin p)),
        (L.flatMap (fun r => (List.finRange p).map (fun s => (r, s)))).countP
          (fun rs => decide (rs.2.val ≠ rs.1.val ∧ rs.2.val % m = rs.1.val % m)) =
        sumList L (fun r =>
          (List.finRange p).countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m))) := by
      intro L
      induction L with
      | nil => simp [sumList]
      | cons r rest ih =>
        rw [List.flatMap_cons, List.countP_append, sumList_cons, ih]
        have hmap : ∀ (M : List (Fin p)),
            (M.map (fun s => (r, s))).countP
              (fun rs => decide (rs.2.val ≠ rs.1.val ∧ rs.2.val % m = rs.1.val % m)) =
            M.countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m)) := by
          intro M
          induction M with
          | nil => rfl
          | cons s t ihm => rw [List.map_cons, List.countP_cons, List.countP_cons, ihm]
        rw [hmap]
    exact hgen (List.finRange p)
  have hcount_le :
      (cwKeys p).countP (fun k => decide ((cwPrimeFamily p m hp.ge_two hm).hash k x =
        (cwPrimeFamily p m hp.ge_two hm).hash k y)) ≤
      sumList (List.finRange p) (fun r =>
        (List.finRange p).countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m))) := by
    rw [← hallPairs_eq]; exact hcount_pairs
  have hsum_le :
      m * sumList (List.finRange p) (fun r =>
        (List.finRange p).countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m))) ≤
      p * (p - 1) := by
    rw [← sumList_mul_left]
    have h1 := sumList_le (List.finRange p)
      (fun r => m * (List.finRange p).countP (fun s => decide (s.val ≠ r.val ∧ s.val % m = r.val % m)))
      (fun _ => p - 1)
      (fun r _ => count_distinct_same_mod_le p m r.val hm r.isLt)
    rw [sumList_const, List.length_finRange] at h1
    exact h1
  have hlen : (cwPrimeFamily p m hp.ge_two hm).keys.length = p * (p - 1) := by
    simp only [cwPrimeFamily, cwKeys_length, Nat.mul_comm]
  rw [hlen]
  exact Nat.le_trans (Nat.mul_le_mul_left m hcount_le) hsum_le

#print axioms expected_collisions_bound
#print axioms exists_injective_hash_when_small
#print axioms cw_prime_is_2universal

end ComplexityTheory.CarterWegmanHashing
