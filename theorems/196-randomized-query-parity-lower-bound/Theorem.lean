/-!
# Theorem 196: Randomized Query Complexity Lower Bound for PARITY (Yao's Minimax Core)

## Formalized Results
1. `parity_shallow_tree_half_error`: Every deterministic Boolean decision tree `T` of depth
   `< n` errs on `PARITY_n` on EXACTLY half of all `2^n` inputs (`2 * errCount = 2^n`).
2. `yao_minimax_randomized_parity_lower_bound`: For every finite randomized query algorithm `R`
   (a nonempty list of deterministic decision trees each of depth `< n`), there exists an input
   `x ∈ {0, 1}^n` on which `R` errs with probability at least `1/2`
   (`2 * errs(R, x) ≥ R.trees.length`). Thus `R(PARITY_n) = n`.
-/

namespace ComplexityTheory.RandomizedQueryParity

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

private theorem sumList_congr {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) : sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumList_cons, sumList_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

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

private theorem countP_eq_sumList {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = sumList L (fun x => if p x then 1 else 0) := by
  induction L with
  | nil => simp [sumList]
  | cons a t ih =>
    rw [List.countP_cons, sumList_cons, ih]
    cases p a <;> simp <;> omega

/-! ### Part 1: Boolean Decision Trees & PARITY_n -/

/-- A deterministic Boolean decision tree on `n` input bits. -/
inductive DecTree (n : Nat) where
  | leaf : Bool → DecTree n
  | query : Fin n → DecTree n → DecTree n → DecTree n

/-- Evaluate a decision tree on `x : Fin n → Bool`. -/
def DecTree.eval {n : Nat} : DecTree n → (Fin n → Bool) → Bool
  | DecTree.leaf b, _ => b
  | DecTree.query i t₀ t₁, x => if x i then t₁.eval x else t₀.eval x

/-- Depth (worst-case number of queries) of a decision tree. -/
def DecTree.depth {n : Nat} : DecTree n → Nat
  | DecTree.leaf _ => 0
  | DecTree.query _ t₀ t₁ => 1 + max t₀.depth t₁.depth

/-- List of coordinates queried by `T` on input `x`. -/
def DecTree.queried {n : Nat} : DecTree n → (Fin n → Bool) → List (Fin n)
  | DecTree.leaf _, _ => []
  | DecTree.query i t₀ t₁, x => i :: (if x i then t₁.queried x else t₀.queried x)

private theorem queried_length_le_depth {n : Nat} (T : DecTree n) (x : Fin n → Bool) :
    (T.queried x).length ≤ T.depth := by
  induction T with
  | leaf _ => simp [DecTree.queried, DecTree.depth]
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [DecTree.queried, DecTree.depth, List.length_cons]
    cases x i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · omega
    · omega

/-- Flip bit `j` of `x : Fin n → Bool`. -/
def flipBit {n : Nat} (x : Fin n → Bool) (j : Fin n) : Fin n → Bool :=
  fun i => if i = j then !x i else x i

private theorem flipBit_self {n : Nat} (x : Fin n → Bool) (j : Fin n) :
    flipBit (flipBit x j) j = x := by
  funext i
  dsimp [flipBit]
  by_cases h : i = j
  · simp [h]
  · simp [h]

private theorem queried_flip_unqueried {n : Nat} (T : DecTree n) (x : Fin n → Bool) (j : Fin n)
    (hj : j ∉ T.queried x) :
    T.queried (flipBit x j) = T.queried x ∧ T.eval (flipBit x j) = T.eval x := by
  induction T with
  | leaf b => exact ⟨rfl, rfl⟩
  | query i t₀ t₁ ih₀ ih₁ =>
    simp only [DecTree.queried, List.mem_cons, not_or] at hj
    have hne : i ≠ j := fun h => hj.1 h.symm
    have hxi : flipBit x j i = x i := by simp [flipBit, hne]
    simp only [DecTree.queried, DecTree.eval, hxi]
    cases hx : x i
    · simp only [hx, Bool.false_eq_true, ite_false] at hj ⊢
      obtain ⟨hq, he⟩ := ih₀ hj.2
      exact ⟨congrArg (i :: ·) hq, he⟩
    · simp only [hx, ite_true] at hj ⊢
      obtain ⟨hq, he⟩ := ih₁ hj.2
      exact ⟨congrArg (i :: ·) hq, he⟩

/-- Parity (XOR of all `n` bits) of `x : Fin n → Bool`. -/
def parity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, x => xor (x ⟨n, Nat.lt_succ_self n⟩) (parity (fun i : Fin n => x ⟨i.val, by omega⟩))

private theorem parity_flipBit : ∀ {n : Nat} (x : Fin n → Bool) (j : Fin n),
    parity (flipBit x j) = !parity x := by
  intro n
  induction n with
  | zero => intro _ j; exact Fin.elim0 j
  | succ n ih =>
    intro x j
    simp only [parity]
    by_cases hj : j.val = n
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
      subst hj_eq
      have htop : flipBit x ⟨n, Nat.lt_succ_self n⟩ ⟨n, Nat.lt_succ_self n⟩ = !x ⟨n, Nat.lt_succ_self n⟩ := by
        simp [flipBit]
      have hrest : (fun i : Fin n => flipBit x ⟨n, Nat.lt_succ_self n⟩ ⟨i.val, by omega⟩) =
          (fun i : Fin n => x ⟨i.val, by omega⟩) := by
        funext i
        have hne : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro h; have hval : i.val = n := congrArg Fin.val h; have := i.isLt; omega
        simp [flipBit, hne]
      rw [htop, hrest]
      cases x ⟨n, Nat.lt_succ_self n⟩ <;> cases parity (fun i : Fin n => x ⟨i.val, by omega⟩) <;> rfl
    · have hjlt : j.val < n := by have := j.isLt; omega
      have htop : flipBit x j ⟨n, Nat.lt_succ_self n⟩ = x ⟨n, Nat.lt_succ_self n⟩ := by
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
          intro h; exact hj (congrArg Fin.val h).symm
        simp [flipBit, hne]
      have hrest : (fun i : Fin n => flipBit x j ⟨i.val, by omega⟩) =
          flipBit (fun i : Fin n => x ⟨i.val, by omega⟩) ⟨j.val, hjlt⟩ := by
        funext i
        dsimp [flipBit]
        by_cases hi : i.val = j.val
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) = j := Fin.ext hi
          have h2 : i = ⟨j.val, hjlt⟩ := Fin.ext hi
          rw [h1, h2]; simp
        · have h1 : (⟨i.val, by omega⟩ : Fin (n + 1)) ≠ j := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨j.val, hjlt⟩ := fun h => hi (congrArg Fin.val h)
          simp [h1, h2]
      rw [htop, hrest, ih]
      cases x ⟨n, Nat.lt_succ_self n⟩ <;> cases parity (fun i : Fin n => x ⟨i.val, by omega⟩) <;> rfl

/-! ### Part 2: Complete Enumeration of `{0, 1}^n` -/

/-- All `2^n` Boolean inputs `Fin n → Bool`, duplicate-free. -/
def allInputs : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allInputs n).map (fun x i => if h : i.val < n then x ⟨i.val, h⟩ else false) ++
      (allInputs n).map (fun x i => if h : i.val < n then x ⟨i.val, h⟩ else true)

private theorem allInputs_length (n : Nat) : (allInputs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allInputs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem mem_allInputs : ∀ (n : Nat) (x : Fin n → Bool), x ∈ allInputs n := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [allInputs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x
    simp only [allInputs, List.mem_append, List.mem_map]
    let x' : Fin n → Bool := fun i => x ⟨i.val, by omega⟩
    cases hlast : x ⟨n, Nat.lt_succ_self n⟩
    · left
      refine ⟨x', ih x', ?_⟩
      funext i
      by_cases h : i.val < n
      · simp [h, x']
      · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
        simp [hi, hlast]
    · right
      refine ⟨x', ih x', ?_⟩
      funext i
      by_cases h : i.val < n
      · simp [h, x']
      · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show i.val = n by have := i.isLt; omega)
        simp [hi, hlast]

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b)
    (L : List α) (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
    exact ⟨fun ⟨b, hb, hfab⟩ => hnd.1 (hinj b a hfab ▸ hb), ih hnd.2⟩

private theorem nodup_allInputs : ∀ (n : Nat), (allInputs n).Nodup := by
  intro n
  induction n with
  | zero => simp [allInputs]
  | succ n ih =>
    simp only [allInputs, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_inj _ _ _ ih
      intro x y hxy
      funext i
      have h := congrFun hxy ⟨i.val, by omega⟩
      simpa [i.isLt] using h
    · apply nodup_map_inj _ _ _ ih
      intro x y hxy
      funext i
      have h := congrFun hxy ⟨i.val, by omega⟩
      simpa [i.isLt] using h
    · intro f hf g hg heq
      subst heq
      simp only [List.mem_map] at hf hg
      obtain ⟨x, _, rfl⟩ := hf
      obtain ⟨y, _, hy⟩ := hg
      have h := congrFun hy ⟨n, Nat.lt_succ_self n⟩
      simp at h

/-! ### Part 3: Canonical Unqueried-Bit Involution & Exact `1/2` Error -/

/-- Find the first element of `L` not in `avoid`. -/
def firstNotIn {α : Type} [DecidableEq α] (avoid : List α) : List α → Option α
  | [] => none
  | a :: rest => if a ∈ avoid then firstNotIn avoid rest else some a

private theorem firstNotIn_spec {α : Type} [DecidableEq α] (avoid L : List α) (a : α)
    (h : firstNotIn avoid L = some a) : a ∈ L ∧ a ∉ avoid := by
  induction L with
  | nil => simp [firstNotIn] at h
  | cons b rest ih =>
    simp only [firstNotIn] at h
    by_cases hb : b ∈ avoid
    · simp only [hb, ite_true] at h
      obtain ⟨hm, hna⟩ := ih h
      exact ⟨List.mem_cons_of_mem b hm, hna⟩
    · simp only [hb, ite_false, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., hb⟩

private theorem firstNotIn_isSome_of_length_lt {α : Type} [DecidableEq α]
    (avoid L : List α) (hnd : L.Nodup) (hlt : avoid.length < L.length) :
    ∃ a, firstNotIn avoid L = some a := by
  induction L generalizing avoid with
  | nil => simp at hlt
  | cons b rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [firstNotIn]
    by_cases hb : b ∈ avoid
    · simp only [hb, ite_true]
      -- `avoid.erase b` has length `avoid.length - 1 < rest.length` and `firstNotIn avoid rest = firstNotIn (avoid.erase b) rest`!
      have hlen_erase : (avoid.erase b).length < rest.length := by
        have hle := List.length_erase_of_mem hb
        have hpos : 0 < avoid.length := by cases avoid with | nil => simp at hb | cons _ _ => simp
        simp only [List.length_cons] at hlt
        omega
      have heq_fni : ∀ (M : List α), b ∉ M → firstNotIn avoid M = firstNotIn (avoid.erase b) M := by
        intro M hbm
        induction M with
        | nil => rfl
        | cons c t ihm =>
          simp only [List.mem_cons, not_or] at hbm
          have hcb : c ≠ b := fun h => hbm.1 h.symm
          have hmem_iff : c ∈ avoid ↔ c ∈ avoid.erase b := (List.mem_erase_of_ne hcb).symm
          simp only [firstNotIn]
          by_cases hc : c ∈ avoid
          · have hc' : c ∈ avoid.erase b := hmem_iff.mp hc
            simp [hc, hc', ihm hbm.2]
          · have hc' : c ∉ avoid.erase b := fun h => hc (hmem_iff.mpr h)
            simp [hc, hc']
      rw [heq_fni rest hnd.1]
      exact ih (avoid.erase b) hnd.2 hlen_erase
    · simp only [hb, ite_false]
      exact ⟨b, rfl⟩

/-- Count bijection lemma: if `inv : α → α` is an involution on a `Nodup` list `L` that maps `L`
    into `L` and flips predicate `p`, then `2 * L.countP p = L.length`. -/
private theorem two_mul_countP_eq_length_of_involution {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (inv : α → α) (p : α → Bool)
    (hmem : ∀ x ∈ L, inv x ∈ L)
    (hinv : ∀ x, inv (inv x) = x)
    (hflip : ∀ x ∈ L, p (inv x) = !p x) :
    2 * L.countP p = L.length := by
  -- Prove `L.countP p ≤ L.countP (fun x => !p x)` and symmetrically `L.countP (fun x => !p x) ≤ L.countP p`!
  have hle : ∀ (q₁ q₂ : α → Bool), (∀ x ∈ L, q₁ x = true → q₂ (inv x) = true) →
      L.countP q₁ ≤ L.countP q₂ := by
    intro q₁ q₂ hq
    have hgen : ∀ (L₁ L₂ : List α), L₁.Nodup →
        (∀ x ∈ L₁, q₁ x = true → inv x ∈ L₂ ∧ q₂ (inv x) = true) →
        L₁.countP q₁ ≤ L₂.countP q₂ := by
      intro L₁ L₂ hnd₁ hsub
      induction L₁ generalizing L₂ with
      | nil => simp
      | cons a t ih =>
        simp only [List.nodup_cons] at hnd₁
        rw [List.countP_cons]
        cases hqa : q₁ a
        · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          exact ih L₂ hnd₁.2 (fun z hz => hsub z (List.mem_cons_of_mem a hz))
        · simp only [ite_true]
          obtain ⟨hm, hq2⟩ := hsub a (List.mem_cons_self ..) hqa
          have herase : ∀ (M : List α) (b : α), b ∈ M → q₂ b = true →
              M.countP q₂ = (M.erase b).countP q₂ + 1 := by
            intro M b hb hqb
            induction M with
            | nil => simp at hb
            | cons c rest ihr =>
              simp only [List.erase_cons]
              by_cases hcb : c = b
              · subst hcb; simp [hqb]
              · have hbeq : (c == b) = false := beq_false_of_ne hcb
                simp only [hbeq, Bool.false_eq_true, ite_false, List.countP_cons]
                simp only [List.mem_cons] at hb
                rcases hb with rfl | hbr
                · exact absurd rfl hcb
                · rw [ihr hbr]; cases q₂ c <;> simp <;> omega
          have hsub' : ∀ z ∈ t, q₁ z = true → inv z ∈ L₂.erase (inv a) ∧ q₂ (inv z) = true := by
            intro z hz hqz
            obtain ⟨hzm, hzq⟩ := hsub z (List.mem_cons_of_mem a hz) hqz
            have hne : inv z ≠ inv a := by
              intro heq
              have hza : z = a := by rw [← hinv z, heq, hinv a]
              exact hnd₁.1 (hza ▸ hz)
            exact ⟨(List.mem_erase_of_ne hne).mpr hzm, hzq⟩
          have hrec := ih (L₂.erase (inv a)) hnd₁.2 hsub'
          rw [herase L₂ (inv a) hm hq2]
          omega
    exact hgen L L hnd (fun x hx hqx => ⟨hmem x hx, hq x hx hqx⟩)
  have h1 : L.countP p ≤ L.countP (fun x => !p x) :=
    hle p (fun x => !p x) (fun x hx hpx => by rw [hflip x hx, hpx]; rfl)
  have h2 : L.countP (fun x => !p x) ≤ L.countP p :=
    hle (fun x => !p x) p (fun x hx hpx => by
      have hpf : p x = false := by cases h : p x <;> simp [h] at hpx ⊢
      rw [hflip x hx, hpf]; rfl)
  have hsum : L.countP p + L.countP (fun x => !p x) = L.length := by
    rw [countP_eq_sumList, countP_eq_sumList, ← sumList_add]
    have h1 : sumList L (fun x => (if p x then 1 else 0) + (if !p x then 1 else 0)) =
        sumList L (fun _ => 1) :=
      sumList_congr L _ _ (fun x _ => by cases p x <;> rfl)
    rw [h1, sumList_const, Nat.mul_one]
  omega

private instance instDecidableEqFinBool {n : Nat} : DecidableEq (Fin n → Bool) := fun f g =>
  if h : (List.finRange n).all (fun i => f i == g i) then
    isTrue (funext fun i => by
      have hm := List.all_eq_true.mp h i (List.mem_finRange i)
      exact beq_iff_eq.mp hm)
  else
    isFalse (fun hfg => h (List.all_eq_true.mpr (fun i _ => beq_iff_eq.mpr (congrFun hfg i))))

/-- **Theorem 196a (Exact 1/2 Error of Shallow Decision Trees on PARITY_n)**:
    Every deterministic decision tree `T : DecTree n` with `T.depth < n` errs on `PARITY_n`
    on EXACTLY half of all `2^n` inputs (`2 * errCount = 2^n`). -/
theorem parity_shallow_tree_half_error {n : Nat} (T : DecTree n) (hdepth : T.depth < n) :
    2 * (allInputs n).countP (fun x => decide (T.eval x ≠ parity x)) = 2 ^ n := by
  have hpos : 0 < n := by omega
  let dflt : Fin n := ⟨0, hpos⟩
  let freeVar : (Fin n → Bool) → Fin n := fun x =>
    match firstNotIn (T.queried x) (List.finRange n) with
    | some j => j
    | none => dflt
  have hfree_not_in : ∀ x, freeVar x ∉ T.queried x := by
    intro x
    have hlt : (T.queried x).length < (List.finRange n).length := by
      rw [List.length_finRange]
      exact Nat.lt_of_le_of_lt (queried_length_le_depth T x) hdepth
    obtain ⟨j, hj⟩ := firstNotIn_isSome_of_length_lt (T.queried x) (List.finRange n) (List.nodup_finRange n) hlt
    have hspec := firstNotIn_spec (T.queried x) (List.finRange n) j hj
    dsimp [freeVar]
    rw [hj]
    exact hspec.2
  let inv : (Fin n → Bool) → (Fin n → Bool) := fun x => flipBit x (freeVar x)
  have hinv_inv : ∀ x, inv (inv x) = x := by
    intro x
    have hq := (queried_flip_unqueried T x (freeVar x) (hfree_not_in x)).1
    have hfv : freeVar (inv x) = freeVar x := by
      dsimp [freeVar, inv]
      rw [hq]
    dsimp [inv]
    rw [hfv, flipBit_self]
  have hinv_flip : ∀ x, decide (T.eval (inv x) ≠ parity (inv x)) = !decide (T.eval x ≠ parity x) := by
    intro x
    have hev := (queried_flip_unqueried T x (freeVar x) (hfree_not_in x)).2
    have hpar := parity_flipBit x (freeVar x)
    dsimp [inv]
    rw [hev, hpar]
    cases T.eval x <;> cases parity x <;> rfl
  have hEq := two_mul_countP_eq_length_of_involution (allInputs n) (nodup_allInputs n)
    inv (fun x => decide (T.eval x ≠ parity x))
    (fun x _ => mem_allInputs n (inv x))
    hinv_inv
    (fun x _ => hinv_flip x)
  rwa [allInputs_length] at hEq

/-! ### Part 4: Yao's Minimax Randomized Query Lower Bound for PARITY_n -/

/-- A finite randomized query algorithm of depth `< d` (uniform over a nonempty list of trees). -/
structure RandQueryAlg (n d : Nat) where
  trees : List (DecTree n)
  nonempty : trees ≠ []
  depth_lt : ∀ T ∈ trees, T.depth < d

/-- **Theorem 196b (Randomized Query Complexity Lower Bound for PARITY_n, Yao 1977)**:
    For every randomized query algorithm `R` of worst-case depth `< n`, there exists an input
    `x ∈ {0, 1}^n` on which `R` errs on at least half of its trees:
    `2 * R.trees.countP (fun T => decide (T.eval x ≠ parity x)) ≥ R.trees.length`. -/
theorem yao_minimax_randomized_parity_lower_bound {n : Nat} (R : RandQueryAlg n n) :
    ∃ x ∈ allInputs n,
      R.trees.length ≤ 2 * R.trees.countP (fun T => decide (T.eval x ≠ parity x)) := by
  -- Double-counting: `2 * ∑_{x ∈ allInputs n} err(R, x) = ∑_{T ∈ R.trees} 2 * err(T) = R.trees.length * 2^n`.
  have htotal :
      2 * sumList (allInputs n) (fun x => R.trees.countP (fun T => decide (T.eval x ≠ parity x))) =
      R.trees.length * (allInputs n).length := by
    have hswap :
        sumList (allInputs n) (fun x => R.trees.countP (fun T => decide (T.eval x ≠ parity x))) =
        sumList R.trees (fun T => (allInputs n).countP (fun x => decide (T.eval x ≠ parity x))) := by
      have h1 : sumList (allInputs n) (fun x => R.trees.countP (fun T => decide (T.eval x ≠ parity x))) =
          sumList (allInputs n) (fun x => sumList R.trees (fun T => if decide (T.eval x ≠ parity x) then 1 else 0)) :=
        sumList_congr (allInputs n) _ _ (fun x _ => countP_eq_sumList R.trees _)
      have h2 : sumList R.trees (fun T => (allInputs n).countP (fun x => decide (T.eval x ≠ parity x))) =
          sumList R.trees (fun T => sumList (allInputs n) (fun x => if decide (T.eval x ≠ parity x) then 1 else 0)) :=
        sumList_congr R.trees _ _ (fun T _ => countP_eq_sumList (allInputs n) _)
      rw [h1, h2, sumList_comm]
    rw [hswap, ← sumList_mul_left]
    have hconst : sumList R.trees (fun T => 2 * (allInputs n).countP (fun x => decide (T.eval x ≠ parity x))) =
        sumList R.trees (fun _ => 2 ^ n) :=
      sumList_congr R.trees _ _ (fun T hT => parity_shallow_tree_half_error T (R.depth_lt T hT))
    rw [hconst, sumList_const, allInputs_length]
  -- Averaging / pigeonhole: if every `x ∈ allInputs n` had `2 * err(R, x) < R.trees.length`,
  -- then `2 * ∑_x err(R, x) < (allInputs n).length * R.trees.length`, contradiction!
  have hpigeon : ∀ {α : Type} (L : List α) (f : α → Nat) (M : Nat),
      L ≠ [] → M * L.length ≤ sumList L f → ∃ x ∈ L, M ≤ f x := by
    intro α L f M hne hsum
    induction L with
    | nil => exact absurd rfl hne
    | cons a t ih =>
      rw [sumList_cons, List.length_cons] at hsum
      by_cases ha : M ≤ f a
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · cases t with
        | nil =>
          simp [sumList] at hsum
          omega
        | cons b rest =>
          have hrec : M * (b :: rest).length ≤ sumList (b :: rest) f := by
            rw [Nat.mul_succ] at hsum
            omega
          obtain ⟨x, hx, hfx⟩ := ih (by simp) hrec
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
  have hall_ne : allInputs n ≠ [] := by
    intro hempty
    have hlen := allInputs_length n
    rw [hempty] at hlen
    simp at hlen
    have hpow : 0 < 2 ^ n := Nat.pow_pos (by omega)
    omega
  rw [← sumList_mul_left] at htotal
  exact hpigeon (allInputs n) (fun x => 2 * R.trees.countP (fun T => decide (T.eval x ≠ parity x)))
    R.trees.length hall_ne (Nat.le_of_eq htotal.symm)

#print axioms parity_shallow_tree_half_error
#print axioms yao_minimax_randomized_parity_lower_bound

end ComplexityTheory.RandomizedQueryParity
