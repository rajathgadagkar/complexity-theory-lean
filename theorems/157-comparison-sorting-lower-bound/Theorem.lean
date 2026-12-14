/-!
# Theorem 157: Comparison Sorting $\Omega(n \log n)$ & Adversary Lower Bounds

Every comparison-based sorting algorithm on `n` distinct elements can be modeled as a
binary decision tree whose leaves output permutations of `{0, ..., n - 1}`. Since there
are `n!` distinct input orderings and a binary tree of depth `d` has at most `2^d` leaves,
any correct comparison sort requires `2^d ≥ n!` (hence `d ≥ ⌈log₂(n!)⌉ = Ω(n log n)`).
Moreover, by a direct adversary argument, finding the maximum of `n` elements requires at
least `n - 1` comparisons.

We formalize both lower bounds constructively in pure Lean 4:
1. `comparison_sorting_lower_bound`: Any comparison decision tree of depth `d` that
   outputs all `n!` permutations of `Fin n` satisfies `n.factorial ≤ 2 ^ d`.
2. `stirling_coarse_lower_bound`: For all `n`, `(n / 2) ^ (n / 2) ≤ n.factorial`,
   establishing the asymptotic `Ω(n log n)` comparison lower bound.
3. `max_finding_adversary_lower_bound`: Any comparison sequence on `n ≥ 1` elements
   producing a unique un-defeated element (the maximum) requires at least `n - 1`
   comparisons.
-/

namespace ComplexityTheory.ComparisonSortingLowerBound

/-- Binary comparison decision tree over `n` elements returning a permutation. -/
inductive CompTree (n : Nat) where
  | leaf (perm : List Nat)
  | node (i j : Fin n) (lt ge : CompTree n)

/-- Depth (worst-case number of comparisons) of a comparison tree. -/
def CompTree.depth {n : Nat} : CompTree n → Nat
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

/-- List of all leaf outputs of a comparison tree. -/
def CompTree.leaves {n : Nat} : CompTree n → List (List Nat)
  | .leaf p => [p]
  | .node _ _ l r => l.leaves ++ r.leaves

/-- Execute a comparison tree on an input array `a : Fin n → Nat`. -/
def CompTree.run {n : Nat} (a : Fin n → Nat) : CompTree n → List Nat
  | .leaf p => p
  | .node i j l r => if a i < a j then l.run a else r.run a

theorem CompTree.run_mem_leaves {n : Nat} (a : Fin n → Nat) :
    ∀ t : CompTree n, t.run a ∈ t.leaves
  | .leaf p => List.mem_cons_self
  | .node i j l r => by
    simp only [CompTree.run, CompTree.leaves, List.mem_append]
    split
    · exact Or.inl (l.run_mem_leaves a)
    · exact Or.inr (r.run_mem_leaves a)

/-- A binary tree of depth `d` has at most `2^d` leaves. -/
theorem CompTree.leaves_length_le_two_pow {n : Nat} :
    ∀ t : CompTree n, t.leaves.length ≤ 2 ^ t.depth
  | .leaf _ => by simp [CompTree.leaves, CompTree.depth]
  | .node _ _ l r => by
    simp only [CompTree.leaves, CompTree.depth, List.length_append]
    have hl := l.leaves_length_le_two_pow
    have hr := r.leaves_length_le_two_pow
    have hml : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hmr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + max l.depth r.depth) = 2 * 2 ^ max l.depth r.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega

/-! ### List Pigeonhole / Injection Bound on Duplicate-Free Lists -/

/-- No-duplicate predicate on lists. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

/-- Remove the first occurrence of `a` from a list (using `BEq`). -/
def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {ys : List α}, a ∈ ys → (eraseFirst a ys).length + 1 = ys.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hx : x = a
    · simp [hx]
    · simp only [hx, ↓reduceIte, List.length_cons]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      have ih := length_eraseFirst_of_mem a hmem
      omega

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {ys : List α}, b ∈ ys → b ∈ eraseFirst a ys
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseFirst]
    by_cases hx : x = a
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact absurd hx hne
      | tail _ h' => exact h'
    · simp only [hx, ↓reduceIte]
      cases h with
      | head => exact List.mem_cons_self
      | tail _ h' => exact List.mem_cons_of_mem x (mem_eraseFirst_of_ne hne h')

/-- If `xs` is duplicate-free and every element of `xs` belongs to `ys`, then
    `xs.length ≤ ys.length`. -/
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, NoDup xs → (∀ a ∈ xs, a ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, .cons hnot hnd, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ a ∈ xs, a ∈ eraseFirst x ys := by
      intro a ha
      have hne : a ≠ x := fun heq => hnot (heq ▸ ha)
      exact mem_eraseFirst_of_ne hne (hsub a (List.mem_cons_of_mem x ha))
    have ih := length_le_of_nodup_subset hnd hsub'
    have herase := length_eraseFirst_of_mem x hx
    simp only [List.length_cons]
    omega

/-! ### Generating All `n!` Permutations with `NoDup` -/

/-- Insert `x` at every position in `xs`. -/
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

theorem insertEverywhere_length (x : Nat) :
    ∀ xs : List Nat, (insertEverywhere x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
    simp [insertEverywhere, List.length_map, insertEverywhere_length x ys]

theorem mem_insertEverywhere_head_ne {x y : Nat} {ys p : List Nat}
    (hxy : x ≠ y) (hp : p ∈ (insertEverywhere x ys).map (y :: ·)) :
    p ≠ x :: y :: ys := by
  intro heq
  rw [List.mem_map] at hp
  obtain ⟨q, _, hq⟩ := hp
  rw [heq] at hq
  exact hxy (List.cons.inj hq).1.symm

theorem insertEverywhere_mem_elem {x : Nat} :
    ∀ {xs p : List Nat}, p ∈ insertEverywhere x xs → ∀ z ∈ p, z = x ∨ z ∈ xs
  | [], p, hp, z, hz => by
    simp [insertEverywhere] at hp
    subst hp
    simp at hz
    exact Or.inl hz
  | y :: ys, p, hp, z, hz => by
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hp
    cases hp with
    | inl heq =>
      subst heq
      cases hz with
      | head => exact Or.inl rfl
      | tail _ hz' => exact Or.inr hz'
    | inr hmap =>
      obtain ⟨q, hq, rfl⟩ := hmap
      cases hz with
      | head => exact Or.inr List.mem_cons_self
      | tail _ hz' =>
        cases insertEverywhere_mem_elem hq z hz' with
        | inl hzx => exact Or.inl hzx
        | inr hzys => exact Or.inr (List.mem_cons_of_mem y hzys)

theorem insertEverywhere_nodup {x : Nat} :
    ∀ {xs : List Nat}, x ∉ xs → NoDup (insertEverywhere x xs)
  | [], _ => .cons (by simp) .nil
  | y :: ys, hnot => by
    have hxy : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    have ih := insertEverywhere_nodup hnot'
    refine .cons ?_ ?_
    · intro hmem
      exact mem_insertEverywhere_head_ne hxy hmem rfl
    · have hmap_nd : ∀ {L : List (List Nat)}, NoDup L → NoDup (L.map (y :: ·)) := by
        intro L hL
        induction hL with
        | nil => exact .nil
        | @cons a as ha _ iha =>
          refine .cons ?_ iha
          intro hm
          rw [List.mem_map] at hm
          obtain ⟨b, hb, hbeq⟩ := hm
          have hab := (List.cons.inj hbeq).2
          exact ha (hab ▸ hb)
      exact hmap_nd ih

/-- Removing the unique occurrence of `x` from any `p ∈ insertEverywhere x xs` recovers `xs`. -/
theorem eraseFirst_insertEverywhere {x : Nat} :
    ∀ {xs p : List Nat}, x ∉ xs → p ∈ insertEverywhere x xs → eraseFirst x p = xs
  | [], p, _, hp => by
    simp [insertEverywhere] at hp
    subst hp
    simp [eraseFirst]
  | y :: ys, p, hnot, hp => by
    have hxy : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hp
    cases hp with
    | inl heq =>
      subst heq
      simp [eraseFirst]
    | inr hmap =>
      obtain ⟨q, hq, rfl⟩ := hmap
      have hyx : y ≠ x := hxy.symm
      simp only [eraseFirst, hyx, ↓reduceIte]
      rw [eraseFirst_insertEverywhere hnot' hq]

/-- Factorial function `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem mem_insertEverywhere_self (x : Nat) : ∀ (xs p : List Nat), p ∈ insertEverywhere x xs → x ∈ p
  | [], p, hp => by simp [insertEverywhere] at hp; subst hp; exact List.mem_cons_self
  | y :: ys, p, hp => by
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hp
    cases hp with
    | inl heq => subst heq; exact List.mem_cons_self
    | inr hmap =>
      obtain ⟨r, hr, rfl⟩ := hmap
      exact List.mem_cons_of_mem y (mem_insertEverywhere_self x ys r hr)

/-- All permutations of `[0, 1, ..., n - 1]`. -/
def allPerms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allPerms n).flatMap (insertEverywhere n)

/-- Every permutation in `allPerms n` has length `n` and elements `< n`. -/
theorem allPerms_props : ∀ n, ∀ p ∈ allPerms n, p.length = n ∧ ∀ z ∈ p, z < n
  | 0, p, hp => by
    simp [allPerms] at hp
    subst hp
    exact ⟨rfl, fun _ h => nomatch h⟩
  | n + 1, p, hp => by
    simp only [allPerms, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨hqlen, hqlt⟩ := allPerms_props n q hq
    have hnot : n ∉ q := fun hm => Nat.lt_irrefl n (hqlt n hm)
    have herase := eraseFirst_insertEverywhere hnot hpq
    have hn_mem : n ∈ p := mem_insertEverywhere_self n q p hpq
    have hlen : (eraseFirst n p).length + 1 = p.length := length_eraseFirst_of_mem n hn_mem
    rw [herase, hqlen] at hlen
    refine ⟨by omega, fun z hz => ?_⟩
    cases insertEverywhere_mem_elem hpq z hz with
    | inl hzn => omega
    | inr hzq => exact Nat.lt_succ_of_lt (hqlt z hzq)

theorem allPerms_length : ∀ n, (allPerms n).length = fact n
  | 0 => rfl
  | n + 1 => by
    simp only [allPerms, fact]
    have hlen_flat : ∀ L : List (List Nat), (∀ q ∈ L, q.length = n) →
        (L.flatMap (insertEverywhere n)).length = L.length * (n + 1) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [insertEverywhere_length, hL q List.mem_cons_self,
            ih (fun r hr => hL r (List.mem_cons_of_mem q hr)), Nat.succ_mul]
        omega
    rw [hlen_flat (allPerms n) (fun q hq => (allPerms_props n q hq).1), allPerms_length n]
    rw [Nat.mul_comm]

theorem noDup_append {α : Type} {xs ys : List α}
    (hxs : NoDup xs) (hys : NoDup ys) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    NoDup (xs ++ ys) := by
  induction hxs with
  | nil => exact hys
  | @cons x xs' hnot _ ih =>
    refine .cons ?_ (ih (fun a ha => hdisj a (List.mem_cons_of_mem x ha)))
    intro hm
    cases List.mem_append.mp hm with
    | inl h1 => exact hnot h1
    | inr h2 => exact hdisj x List.mem_cons_self h2

theorem allPerms_nodup : ∀ n, NoDup (allPerms n)
  | 0 => .cons (by simp) .nil
  | n + 1 => by
    simp only [allPerms]
    have hnd := allPerms_nodup n
    have hbound : ∀ q ∈ allPerms n, n ∉ q :=
      fun q hq hm => Nat.lt_irrefl n ((allPerms_props n q hq).2 n hm)
    generalize hL : allPerms n = L at hnd hbound
    clear hL
    induction hnd with
    | nil => exact .nil
    | @cons q qs hnot _ ih =>
      simp only [List.flatMap_cons]
      have hqnot : n ∉ q := hbound q List.mem_cons_self
      apply noDup_append (insertEverywhere_nodup hqnot)
        (ih (fun r hr => hbound r (List.mem_cons_of_mem q hr)))
      intro p hp hm
      rw [List.mem_flatMap] at hm
      obtain ⟨r, hr, hpr⟩ := hm
      have hrnot : n ∉ r := hbound r (List.mem_cons_of_mem q hr)
      have hqeq : eraseFirst n p = q := eraseFirst_insertEverywhere hqnot hp
      have hreq : eraseFirst n p = r := eraseFirst_insertEverywhere hrnot hpr
      rw [hqeq] at hreq
      exact hnot (hreq ▸ hr)

/-- **Comparison Sorting Lower Bound**:
    If a comparison decision tree `t : CompTree n` is surjective onto all `n!`
    permutations of `{0, ..., n - 1}` (as any correct comparison sorting algorithm
    must be), then `n! ≤ 2 ^ t.depth`. -/
theorem comparison_sorting_lower_bound {n : Nat} (t : CompTree n)
    (hCorrect : ∀ p ∈ allPerms n, ∃ a : Fin n → Nat, t.run a = p) :
    fact n ≤ 2 ^ t.depth := by
  have hsub : ∀ p ∈ allPerms n, p ∈ t.leaves := by
    intro p hp
    obtain ⟨a, ha⟩ := hCorrect p hp
    rw [← ha]
    exact t.run_mem_leaves a
  have hle := length_le_of_nodup_subset (allPerms_nodup n) hsub
  rw [allPerms_length] at hle
  exact Nat.le_trans hle t.leaves_length_le_two_pow

/-- **Stirling-Type Lower Bound**: `(n / 2) ^ (n / 2) ≤ n!`, yielding
    `t.depth ≥ (n / 2) log₂(n / 2) = Ω(n log n)`. -/
theorem half_pow_le_factorial (n : Nat) : (n / 2) ^ (n / 2) ≤ fact n := by
  have hpos_fact : ∀ m, 1 ≤ fact m := by
    intro m; induction m with | zero => decide | succ m ih => simp only [fact]; have : 1 * 1 ≤ (m + 1) * fact m := Nat.mul_le_mul (by omega) ih; omega
  have hprod : ∀ k m, m ^ k ≤ fact (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp [Nat.pow_zero]; exact hpos_fact m
    | succ k ih =>
      intro m
      have h1 : m + (k + 1) = (m + k) + 1 := by omega
      rw [h1, fact, Nat.pow_succ]
      have ih_m := ih m
      have hm_le : m ≤ m + k + 1 := by omega
      calc m ^ k * m
          ≤ fact (m + k) * (m + k + 1) := Nat.mul_le_mul ih_m hm_le
        _ = (m + k + 1) * fact (m + k) := Nat.mul_comm _ _
  have hle : n / 2 + n / 2 ≤ n := by omega
  have hmono : ∀ {a b}, a ≤ b → fact a ≤ fact b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step k _ ih =>
      simp only [fact]
      have hpos : 1 ≤ k + 1 := by omega
      calc fact a ≤ fact k := ih
        _ = 1 * fact k := (Nat.one_mul _).symm
        _ ≤ (k + 1) * fact k := Nat.mul_le_mul_right _ hpos
  exact Nat.le_trans (hprod (n / 2) (n / 2)) (hmono hle)

/-! ### Part 2: Adversary Lower Bound for Finding the Maximum (`n - 1` Comparisons) -/

/-- Each comparison `(winner, loser)` marks at most one element as defeated.
    If after `k` comparisons at most `1` element of `Fin n` remains undefeated,
    then `k ≥ n - 1`. -/
theorem max_finding_adversary_lower_bound {n : Nat} (losers : List (Fin n))
    (hUniqueUndefeated : ∃ w : Fin n, ∀ i : Fin n, i ≠ w → i ∈ losers) :
    n - 1 ≤ losers.length := by
  obtain ⟨w, hw⟩ := hUniqueUndefeated
  -- Filter `List.finRange n` to remove `w`: it has length `n - 1`, is duplicate-free,
  -- and is a subset of `losers`.
  have hrange_nd : ∀ {m : Nat}, NoDup (List.finRange m) := by
    intro m
    have haux : ∀ (L : List (Fin m)), L.Nodup → NoDup L := by
      intro L hL
      induction L with
      | nil => exact .nil
      | cons a as ih =>
        rw [List.nodup_cons] at hL
        exact .cons hL.1 (ih hL.2)
    exact haux (List.finRange m) (List.nodup_finRange m)
  have hmem_w : w ∈ List.finRange n := List.mem_finRange w
  have herase_len : (eraseFirst w (List.finRange n)).length + 1 = (List.finRange n).length :=
    length_eraseFirst_of_mem w hmem_w
  rw [List.length_finRange] at herase_len
  have hnd_erase : ∀ {α : Type} [DecidableEq α] (a : α) {L : List α},
      NoDup L → NoDup (eraseFirst a L) := by
    intro α _ a L hL
    induction hL with
    | nil => exact .nil
    | @cons x xs hnot _ ih =>
      simp only [eraseFirst]
      split
      · assumption
      · refine .cons ?_ ih
        intro hm
        have hmem_orig : ∀ {ys : List α}, x ∈ eraseFirst a ys → x ∈ ys := by
          intro ys hy
          induction ys with
          | nil => simp [eraseFirst] at hy
          | cons y ys' ihy =>
            simp only [eraseFirst] at hy
            split at hy
            · exact List.mem_cons_of_mem y hy
            · cases hy with
              | head => exact List.mem_cons_self
              | tail _ hy' => exact List.mem_cons_of_mem y (ihy hy')
        exact hnot (hmem_orig hm)
  have hsub : ∀ i ∈ eraseFirst w (List.finRange n), i ∈ losers := by
    intro i hi
    have hne : i ≠ w := by
      intro heq
      subst heq
      -- `w` cannot remain in `eraseFirst w` of a `NoDup` list
      have hnot_in : ∀ {L : List (Fin n)}, NoDup L → i ∉ eraseFirst i L := by
        intro L hL
        induction hL with
        | nil => simp [eraseFirst]
        | @cons x xs hnot _ ih =>
          simp only [eraseFirst]
          split
          · next hx => subst hx; exact hnot
          · next hx =>
            intro hm
            cases hm with
            | head => exact hx rfl
            | tail _ hm' => exact ih hm'
      exact hnot_in hrange_nd hi
    exact hw i hne
  have hle := length_le_of_nodup_subset (hnd_erase w hrange_nd) hsub
  omega

#print axioms comparison_sorting_lower_bound
#print axioms half_pow_le_factorial
#print axioms max_finding_adversary_lower_bound

end ComplexityTheory.ComparisonSortingLowerBound
