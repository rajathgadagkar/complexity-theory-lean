/-!
# Randomized Communication Complexity: Equality & Newman's Theorem (1991)

Zero-dependency Lean 4 formalization of two cornerstone results in randomized
two-party communication complexity:

1. **Public-Coin Randomized Protocol for Equality (`eq_pub_completeness`,
   `eq_pub_soundness`, `eq_pub_amplified`)**:
   Whereas deterministic communication complexity satisfies `D(EQ_n) ≥ n`,
   sharing a public random string `r ∈ F₂^n` lets Alice send just **1 bit**
   `⟨r, x⟩` so Bob checks `⟨r, x⟩ = ⟨r, y⟩`:
   - Completeness: error `0` when `x = y`.
   - Soundness: error exactly `1 / 2` when `x ≠ y`, dropping to `2^(-k)` with
     `k` bits of communication.

2. **Newman's Theorem (1991) (`newmans_theorem`, `newmans_theorem_nbit`)**:
   Every public-coin randomized protocol over `n`-bit inputs `{0, 1}^n × {0, 1}^n`
   with error `≤ 1 / 12` (over an arbitrarily large public random space `Ω`) can
   be simulated by a **private-coin** protocol sampling uniformly from a fixed
   list `T` of only `t = 6 n + 3 = O(n)` public strings — adding only
   `⌈log₂(6n + 3)⌉ = O(log n)` bits of communication — while achieving error
   strictly `< 1 / 3` on *every* input `(x, y)`.

   Proved completely from first principles over `Nat` via an **exact integer
   Chernoff bound** (`chernoff_one_twelfth`) using moment weight `4^(#errors)`
   and the elementary inequality `2 · 125 = 250 < 256` (zero real analysis,
   zero floating point, zero `exp`).
-/

namespace ComplexityTheory.RandomizedCommNewman

/-! ## 1. Public-Coin Protocol for Equality `EQ_n` -/

abbrev Vec (n : Nat) := Fin n → Bool

def vxor {n : Nat} (x y : Vec n) : Vec n := fun i => xor (x i) (y i)

def flip {n : Nat} (a : Vec n) (i : Fin n) : Vec n :=
  fun j => if j = i then !(a j) else a j

private theorem flip_self {n : Nat} (a : Vec n) (i : Fin n) : flip a i i = !(a i) := by
  simp [flip]

private theorem flip_ne {n : Nat} (a : Vec n) {i j : Fin n} (h : j ≠ i) : flip a i j = a j := by
  simp [flip, h]

private theorem flip_involutive {n : Nat} (a : Vec n) (i : Fin n) : flip (flip a i) i = a := by
  funext j; by_cases h : j = i <;> simp [flip, h]

private theorem flip_left_inj {n : Nat} (i : Fin n) {a₁ a₂ : Vec n}
    (h : flip a₁ i = flip a₂ i) : a₁ = a₂ := by
  have := congrArg (fun v => flip v i) h
  simpa [flip_involutive] using this

def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) := Fin.cases b v

private theorem consVec_inj {n : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Vec n}
    (h : consVec b₁ v₁ = consVec b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ :=
  ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩

def allVecs : (n : Nat) → List (Vec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length : ∀ n, (allVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by simp [allVecs, allVecs_length n, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs : ∀ {n} (v : Vec n), v ∈ allVecs n
  | 0, v => by simp only [allVecs, List.mem_singleton]; funext i; exact Fin.elim0 i
  | n + 1, v => by
    have hv : v = consVec (v 0) (fun i => v i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hv]; simp only [allVecs, List.mem_append, List.mem_map]
    cases v 0
    · left; exact ⟨fun i => v i.succ, mem_allVecs _, rfl⟩
    · right; exact ⟨fun i => v i.succ, mem_allVecs _, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β}
    (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hl.1 (hf a' a heq ▸ ha')

theorem allVecs_nodup : ∀ n, (allVecs n).Nodup
  | 0 => by simp [allVecs]
  | n + 1 => by
    rw [allVecs, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup n),
            nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup n), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    have hb := (consVec_inj heq).1; cases hb

def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, v => xor (a 0 && v 0) (dot (fun i => a i.succ) (fun i => v i.succ))

private theorem bool_and_xor_distrib (a x y : Bool) :
    (a && xor x y) = xor (a && x) (a && y) := by cases a <;> cases x <;> cases y <;> rfl

private theorem bool_xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

theorem dot_xor_right : {n : Nat} → (a x y : Vec n) →
    dot a (vxor x y) = xor (dot a x) (dot a y)
  | 0, _, _, _ => rfl
  | _ + 1, a, x, y => by
    rw [dot, dot, dot]
    change xor (a 0 && xor (x 0) (y 0))
      (dot (fun i => a i.succ) (vxor (fun i => x i.succ) (fun i => y i.succ))) = _
    rw [dot_xor_right (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ),
      bool_and_xor_distrib, bool_xor_four]

theorem dot_flip_left : {n : Nat} → (a v : Vec n) → (i : Fin n) →
    v i = true → dot (flip a i) v = !(dot a v)
  | 0, _, _, i, _ => Fin.elim0 i
  | n + 1, a, v, i, hvi => by
    revert hvi
    refine Fin.cases ?_ ?_ i
    · intro hv0
      have htail : (fun j : Fin n => flip a 0 j.succ) = (fun j => a j.succ) := by
        funext j; exact flip_ne a (Fin.succ_ne_zero j)
      rw [dot, dot, flip_self, hv0, htail]; simp
    · intro i' hvi'
      have h0 : flip a i'.succ 0 = a 0 := flip_ne a (Fin.succ_ne_zero i').symm
      have htail : (fun j : Fin n => flip a i'.succ j.succ) =
          flip (fun j => a j.succ) i' := by
        funext j
        by_cases h : j = i'
        · subst h; simp [flip]
        · have h' : j.succ ≠ i'.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [flip, h, h']
      rw [dot, dot, h0, htail, dot_flip_left (fun j => a j.succ) (fun j => v j.succ) i' hvi',
        bool_xor_not_right]

private theorem nodup_le_length_of_inj {α β : Type}
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup) (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hA
    have haB : f a ∈ B := hmem a (List.mem_cons_self ..)
    have ⟨B₁, B₂, hB⟩ := List.append_of_mem haB
    have hrest : rest.length ≤ (B₁ ++ B₂).length := by
      apply ih (B₁ ++ B₂) hA.2
      · intro a' ha'
        have hmem' : f a' ∈ B := hmem a' (List.mem_cons_of_mem a ha')
        rw [hB] at hmem'
        simp only [List.mem_append, List.mem_cons] at hmem' ⊢
        rcases hmem' with h1 | hEq | h2
        · exact Or.inl h1
        · exact absurd (hinj a' (List.mem_cons_of_mem a ha') a (List.mem_cons_self ..) hEq)
            (fun heq => hA.1 (heq ▸ ha'))
        · exact Or.inr h2
      · intro a₁ h1 a₂ h2 heq
        exact hinj a₁ (List.mem_cons_of_mem a h1) a₂ (List.mem_cons_of_mem a h2) heq
    rw [hB]; simp only [List.length_append, List.length_cons] at hrest ⊢; omega

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- 1-bit public-coin randomized protocol for `EQ_n`:
    Alice sends `⟨r, x⟩`, Bob accepts iff `⟨r, x⟩ = ⟨r, y⟩`. -/
def eqPubProto {n : Nat} (r x y : Vec n) : Bool :=
  (dot r x) == (dot r y)

/-- **Completeness of 1-bit Public-Coin Equality**:
    When `x = y`, `eqPubProto r x y = true` for all `2^n` public strings `r`. -/
theorem eq_pub_completeness {n : Nat} (x : Vec n) :
    ((allVecs n).filter (fun r => eqPubProto r x x)).length = 2 ^ n := by
  have hall : (allVecs n).filter (fun r => eqPubProto r x x) = allVecs n := by
    rw [List.filter_eq_self]; intro r _; simp [eqPubProto]
  rw [hall, allVecs_length]

/-- **Soundness of 1-bit Public-Coin Equality**:
    When `x ≠ y`, `eqPubProto r x y = true` for exactly `2^(n - 1)` of the `2^n` public strings
    (false-positive probability exactly `1 / 2`). -/
theorem eq_pub_soundness {n : Nat} {x y : Vec n} (hne : x ≠ y) :
    ((allVecs n).filter (fun r => eqPubProto r x y)).length = 2 ^ (n - 1) := by
  have hdiff : ∃ i : Fin n, vxor x y i = true := by
    apply Classical.byContradiction
    intro hno; apply hne; funext i
    have hfalse : vxor x y i = false := by
      cases h : vxor x y i
      · rfl
      · exact absurd ⟨i, h⟩ hno
    simp only [vxor] at hfalse
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hfalse ⊢
  rcases hdiff with ⟨i, hvi⟩
  have hfun : (fun r : Vec n => eqPubProto r x y) = (fun r => !(dot r (vxor x y))) := by
    funext r
    simp only [eqPubProto, dot_xor_right]
    cases dot r x <;> cases dot r y <;> rfl
  rw [hfun]
  have heq : ((allVecs n).filter (fun r => !(dot r (vxor x y)))).length =
      ((allVecs n).filter (fun r => dot r (vxor x y))).length := by
    apply Nat.le_antisymm
    · apply nodup_le_length_of_inj _ _ (fun r => flip r i) ((allVecs_nodup n).filter _)
      · intro r hr; rw [List.mem_filter] at hr ⊢
        exact ⟨mem_allVecs _, by rw [dot_flip_left r _ i hvi]; exact hr.2⟩
      · intro r₁ _ r₂ _ h; exact flip_left_inj i h
    · apply nodup_le_length_of_inj _ _ (fun r => flip r i) ((allVecs_nodup n).filter _)
      · intro r hr; rw [List.mem_filter] at hr ⊢
        exact ⟨mem_allVecs _, by rw [dot_flip_left r _ i hvi, Bool.not_not]; exact hr.2⟩
      · intro r₁ _ r₂ _ h; exact flip_left_inj i h
  have hsum := filter_length_add_not (allVecs n) (fun r => dot r (vxor x y))
  rw [allVecs_length] at hsum
  have hn : n ≥ 1 := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_two]
  omega

/-! ## 2. Exact Integer Chernoff Bound (`weight = 4^(#errors)`) -/

/-- All `t`-tuples of elements drawn from `Ω`. -/
def allTuples {R : Type} (Ω : List R) : Nat → List (List R)
  | 0 => [[]]
  | t + 1 => Ω.flatMap (fun r => (allTuples Ω t).map (r :: ·))

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

theorem allTuples_length {R : Type} (Ω : List R) :
    ∀ t, (allTuples Ω t).length = Ω.length ^ t
  | 0 => rfl
  | t + 1 => by
    rw [allTuples, length_flatMap_const Ω _ (Ω.length ^ t)]
    · rw [Nat.pow_succ, Nat.mul_comm]
    · intro r _; simp [allTuples_length Ω t]

theorem allTuples_mem_length {R : Type} (Ω : List R) :
    ∀ {t T}, T ∈ allTuples Ω t → T.length = t
  | 0, T, h => by simp only [allTuples, List.mem_singleton] at h; subst h; rfl
  | t + 1, T, h => by
    simp only [allTuples, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨_, _, T', hT', rfl⟩
    simp [allTuples_mem_length Ω hT']

/-- `k`-bit amplified public-coin equality: repeats `eqPubProto` `k` times. -/
def eqPubAmplified {n : Nat} (rs : List (Vec n)) (x y : Vec n) : Bool :=
  rs.all (fun r => eqPubProto r x y)

private theorem filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map (fun a => ((f a).filter p).length)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, ih]

private theorem filter_map_eq {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

private theorem sum_map_ite_const {α : Type} (l : List α) (q : α → Bool) (c : Nat) :
    (l.map (fun a => if q a then c else 0)).sum = (l.filter q).length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases q a
    · simp [ih]
    · simp [ih, Nat.succ_mul, Nat.add_comm]

/-- **Soundness of `k`-bit Amplified Public-Coin Equality**:
    When `x ≠ y`, the false-positive count out of `(2^n)^k` is `(2^(n - 1))^k` (error `2^(-k)`). -/
theorem eq_pub_amplified {n : Nat} {x y : Vec n} (hne : x ≠ y) :
    ∀ k : Nat,
      ((allTuples (allVecs n) k).filter (fun rs => eqPubAmplified rs x y)).length =
      (2 ^ (n - 1)) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [allTuples, filter_flatMap_length]
    have hinner : ∀ r : Vec n,
        (((allTuples (allVecs n) k).map (r :: ·)).filter (fun rs => eqPubAmplified rs x y)).length =
        if eqPubProto r x y then (2 ^ (n - 1)) ^ k else 0 := by
      intro r
      rw [filter_map_eq]
      cases hr : eqPubProto r x y
      · have hnil : (allTuples (allVecs n) k).filter (fun rs => eqPubAmplified (r :: rs) x y) = [] := by
          rw [List.filter_eq_nil_iff]
          intro rs _; simp [eqPubAmplified, List.all_cons, hr]
        rw [hnil]; rfl
      · have hfun : (fun rs => eqPubAmplified (r :: rs) x y) = (fun rs => eqPubAmplified rs x y) := by
          funext rs; simp [eqPubAmplified, List.all_cons, hr]
        rw [hfun]; simp [eq_pub_amplified hne k]
    have hmap : ((allVecs n).map (fun r =>
        (((allTuples (allVecs n) k).map (r :: ·)).filter (fun rs => eqPubAmplified rs x y)).length)) =
        (allVecs n).map (fun r => if eqPubProto r x y then (2 ^ (n - 1)) ^ k else 0) := by
      congr 1; funext r; exact hinner r
    rw [hmap, sum_map_ite_const, eq_pub_soundness hne, Nat.pow_succ, Nat.mul_comm]

private theorem sum_flatMap {α β : Type} (l : List α) (f : α → List β) (w : β → Nat) :
    ((l.flatMap f).map w).sum = (l.map (fun a => ((f a).map w).sum)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem sum_map_mul_left {α : Type} (l : List α) (c : Nat) (w : α → Nat) :
    (l.map (fun a => c * w a)).sum = c * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_weight_single {R : Type} (Ω : List R) (bad : R → Bool) (c : Nat) :
    (Ω.map (fun r => (if bad r then 4 else 1) * c)).sum =
    (Ω.length + 3 * (Ω.filter bad).length) * c := by
  induction Ω with
  | nil => simp
  | cons r rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
    cases bad r
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul, ih, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [↓reduceIte, List.length_cons, ih, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega

/-- **Exact Integer MGF Identity**:
    `∑_{T ∈ Ω^t} 4^(#errors in T) = (|Ω| + 3 · |Bad|)^t`. -/
theorem sum_weight_allTuples {R : Type} (Ω : List R) (bad : R → Bool) :
    ∀ t : Nat,
      ((allTuples Ω t).map (fun T => 4 ^ (T.filter bad).length)).sum =
      (Ω.length + 3 * (Ω.filter bad).length) ^ t
  | 0 => by simp [allTuples]
  | t + 1 => by
    rw [allTuples, sum_flatMap]
    have hinner : ∀ r : R,
        (((allTuples Ω t).map (r :: ·)).map (fun T => 4 ^ (T.filter bad).length)).sum =
        (if bad r then 4 else 1) * (Ω.length + 3 * (Ω.filter bad).length) ^ t := by
      intro r
      rw [List.map_map]
      have hfn : ((fun T => 4 ^ (T.filter bad).length) ∘ (r :: ·)) =
          (fun T => (if bad r then 4 else 1) * 4 ^ (T.filter bad).length) := by
        funext T
        simp only [Function.comp, List.filter_cons]
        cases bad r
        · simp
        · simp [Nat.pow_succ, Nat.mul_comm]
      rw [hfn, sum_map_mul_left, sum_weight_allTuples Ω bad t]
    have hmap : (Ω.map (fun r =>
        (((allTuples Ω t).map (r :: ·)).map (fun T => 4 ^ (T.filter bad).length)).sum)) =
        Ω.map (fun r => (if bad r then 4 else 1) * (Ω.length + 3 * (Ω.filter bad).length) ^ t) := by
      congr 1; funext r; exact hinner r
    rw [hmap, sum_weight_single, Nat.pow_succ, Nat.mul_comm]

/-- Markov's inequality for `4^(#errors)`. -/
private theorem markov_four_pow {α : Type} (L : List α) (f : α → Nat) (s : Nat) :
    4 ^ s * (L.filter (fun a => decide (s ≤ f a))).length ≤ (L.map (fun a => 4 ^ f a)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : s ≤ f a
    · simp only [h, decide_true, ↓reduceIte, List.length_cons, Nat.mul_succ]
      have hpow : 4 ^ s ≤ 4 ^ f a := Nat.pow_le_pow_right (by omega) h
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- **Pure-`Nat` Exponential Chernoff Bound**:
    If `12 · |Bad| ≤ |Ω|` (error probability `≤ 1 / 12`) and `m ≥ 1`, then out of
    `|Ω|^(3m)` tuples of length `3m`, strictly fewer than `|Ω|^(3m) / 2^m` tuples
    suffer `≥ m` errors (error rate `≥ 1 / 3`). -/
theorem chernoff_one_twelfth {R : Type} (Ω : List R) (hne : Ω ≠ [])
    (bad : R → Bool) (hsmall : 12 * (Ω.filter bad).length ≤ Ω.length)
    {m : Nat} (hm : m ≥ 1) :
    2 ^ m *
      ((allTuples Ω (3 * m)).filter (fun T => decide (m ≤ (T.filter bad).length))).length <
    Ω.length ^ (3 * m) := by
  have hMpos : 0 < Ω.length := by
    cases Ω with | nil => exact absurd rfl hne | cons _ _ => simp
  have hmarkov := markov_four_pow (allTuples Ω (3 * m)) (fun T => (T.filter bad).length) m
  rw [sum_weight_allTuples] at hmarkov
  have h4le : 4 * (Ω.length + 3 * (Ω.filter bad).length) ≤ 5 * Ω.length := by omega
  have hpow1 : 4 ^ (3 * m) * (Ω.length + 3 * (Ω.filter bad).length) ^ (3 * m) ≤
      5 ^ (3 * m) * Ω.length ^ (3 * m) := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h4le (3 * m)
  have h256 : 4 ^ (3 * m) * 4 ^ m = 256 ^ m := by
    rw [← Nat.pow_add]
    have h4m : 3 * m + m = 4 * m := by omega
    rw [h4m, Nat.pow_mul]
  have h125 : 5 ^ (3 * m) = 125 ^ m := by
    rw [Nat.pow_mul]
  have h250_lt_256 : 2 ^ m * 125 ^ m < 256 ^ m := by
    rw [← Nat.mul_pow]
    change 250 ^ m < 256 ^ m
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  let badTuples := ((allTuples Ω (3 * m)).filter (fun T => decide (m ≤ (T.filter bad).length))).length
  have hbound : 256 ^ m * badTuples ≤ 125 ^ m * Ω.length ^ (3 * m) := by
    calc 256 ^ m * badTuples
        = 4 ^ (3 * m) * (4 ^ m * badTuples) := by rw [← Nat.mul_assoc, h256]
      _ ≤ 4 ^ (3 * m) * (Ω.length + 3 * (Ω.filter bad).length) ^ (3 * m) :=
          Nat.mul_le_mul_left _ hmarkov
      _ ≤ 5 ^ (3 * m) * Ω.length ^ (3 * m) := hpow1
      _ = 125 ^ m * Ω.length ^ (3 * m) := by rw [h125]
  have hmul_lt : 256 ^ m * (2 ^ m * badTuples) < 256 ^ m * Ω.length ^ (3 * m) := by
    calc 256 ^ m * (2 ^ m * badTuples)
        = 2 ^ m * (256 ^ m * badTuples) := Nat.mul_left_comm _ _ _
      _ ≤ 2 ^ m * (125 ^ m * Ω.length ^ (3 * m)) := Nat.mul_le_mul_left _ hbound
      _ = (2 ^ m * 125 ^ m) * Ω.length ^ (3 * m) := (Nat.mul_assoc _ _ _).symm
      _ < 256 ^ m * Ω.length ^ (3 * m) :=
          Nat.mul_lt_mul_of_pos_right h250_lt_256 (Nat.pow_pos hMpos)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-! ## 3. Newman's Theorem (1991) -/

private theorem filter_length_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

private theorem filter_any_length_le {α β : Type} (X : List α) (Y : List β)
    (R : α → β → Bool) (M : Nat)
    (hM : ∀ y ∈ Y, (X.filter (fun x => R x y)).length ≤ M) :
    (X.filter (fun x => Y.any (fun y => R x y))).length ≤ Y.length * M := by
  induction Y with
  | nil => simp
  | cons y rest ih =>
    have hstep : (X.filter (fun x => (y :: rest).any (fun y' => R x y'))).length ≤
        (X.filter (fun x => R x y)).length +
        (X.filter (fun x => rest.any (fun y' => R x y'))).length := by
      simpa only [List.any_cons] using
        filter_length_or_le X (fun x => R x y) (fun x => rest.any (fun y' => R x y'))
    have h1 := hM y (List.mem_cons_self ..)
    have h2 := ih (fun y' hy' => hM y' (List.mem_cons_of_mem y hy'))
    simp only [List.length_cons, Nat.succ_mul]
    omega

private theorem exists_false_of_filter_lt {α : Type} (X : List α) (p : α → Bool)
    (hlt : (X.filter p).length < X.length) :
    ∃ x ∈ X, p x = false := by
  induction X with
  | nil => simp at hlt
  | cons x rest ih =>
    simp only [List.filter_cons, List.length_cons] at hlt
    cases hp : p x
    · exact ⟨x, List.mem_cons_self .., hp⟩
    · simp only [hp, ↓reduceIte, List.length_cons] at hlt
      rcases ih (by omega) with ⟨x', hx', hpx'⟩
      exact ⟨x', List.mem_cons_of_mem x hx', hpx'⟩

/-- **Newman's Theorem (1991) — General Form**:
    Let `inputs` be a finite input domain with `|inputs| ≤ 2^m` (`m ≥ 1`), `Ω` a finite
    nonempty public-coin space, and `err : α → R → Bool` a public-coin protocol's error
    indicator with error `≤ 1 / 12` on every `x ∈ inputs`.
    Then there exists a fixed list `T` of `3 * m` public strings from `Ω` such that
    sampling uniformly from `T` (using only `⌈log₂(3m)⌉` private random bits!) yields
    error strictly `< 1 / 3` on *every* `x ∈ inputs`. -/
theorem newmans_theorem {α R : Type} (inputs : List α) (Ω : List R) (hne : Ω ≠ [])
    (err : α → R → Bool)
    (herr : ∀ x ∈ inputs, 12 * (Ω.filter (err x)).length ≤ Ω.length)
    {m : Nat} (hm : m ≥ 1) (hsize : inputs.length ≤ 2 ^ m) :
    ∃ T : List R, T.length = 3 * m ∧
      (∀ r ∈ T, r ∈ Ω) ∧
      ∀ x ∈ inputs, 3 * (T.filter (err x)).length < T.length := by
  have hMpos : 0 < Ω.length ^ (3 * m) := by
    cases Ω with | nil => exact absurd rfl hne | cons _ _ => exact Nat.pow_pos (by simp)
  -- Each input `x ∈ inputs` has strictly `< |Ω|^(3m) / 2^m` bad tuples
  let badPred : List R → α → Bool := fun T x => decide (m ≤ (T.filter (err x)).length)
  have hper : ∀ x ∈ inputs,
      2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => badPred T x)).length <
      Ω.length ^ (3 * m) :=
    fun x hx => chernoff_one_twelfth Ω hne (err x) (herr x hx) hm
  -- Union bound over `x ∈ inputs`:
  have hsum_lt :
      2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => inputs.any (fun x => badPred T x))).length <
      2 ^ m * Ω.length ^ (3 * m) := by
    -- Sum `2^m * count(x)` over `x ∈ inputs`
    have hstep : ∀ (L : List α), (∀ x ∈ L,
        2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => badPred T x)).length <
        Ω.length ^ (3 * m)) →
        2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => L.any (fun x => badPred T x))).length ≤
        L.length * Ω.length ^ (3 * m) ∧
        (L ≠ [] →
          2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => L.any (fun x => badPred T x))).length <
          L.length * Ω.length ^ (3 * m)) := by
      have hff : ∀ (A : List (List R)), A.filter (fun _ => false) = [] := by
        intro A; induction A with | nil => rfl | cons _ _ ihA => simp [ihA]
      intro L hL
      induction L with
      | nil => simp [hff]
      | cons x rest ih =>
        have h1 := hL x (List.mem_cons_self ..)
        have h2 := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        have hor : ((allTuples Ω (3 * m)).filter (fun T => (x :: rest).any (fun y => badPred T y))).length ≤
            ((allTuples Ω (3 * m)).filter (fun T => badPred T x)).length +
            ((allTuples Ω (3 * m)).filter (fun T => rest.any (fun y => badPred T y))).length := by
          simpa only [List.any_cons] using
            filter_length_or_le (allTuples Ω (3 * m)) (fun T => badPred T x)
              (fun T => rest.any (fun y => badPred T y))
        have hmul_or :
            2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => (x :: rest).any (fun y => badPred T y))).length ≤
            2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => badPred T x)).length +
            2 ^ m * ((allTuples Ω (3 * m)).filter (fun T => rest.any (fun y => badPred T y))).length := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hor
        rw [List.length_cons, Nat.succ_mul rest.length]
        exact ⟨by omega, fun _ => by omega⟩
    cases h_in : inputs with
    | nil =>
      have hff : (allTuples Ω (3 * m)).filter (fun _ => false) = [] := by
        rw [List.filter_eq_nil_iff]; intro _ _ h; cases h
      simp only [List.any_nil, hff, List.length_nil, Nat.mul_zero]
      exact Nat.mul_pos (Nat.two_pow_pos m) hMpos
    | cons x₀ rest =>
      rw [← h_in]
      have hlt1 := (hstep inputs hper).2 (by rw [h_in]; exact List.cons_ne_nil _ _)
      have hle2 : inputs.length * Ω.length ^ (3 * m) ≤ 2 ^ m * Ω.length ^ (3 * m) :=
        Nat.mul_le_mul_right _ hsize
      exact Nat.lt_of_lt_of_le hlt1 hle2
  have hlt : ((allTuples Ω (3 * m)).filter (fun T => inputs.any (fun x => badPred T x))).length <
      (allTuples Ω (3 * m)).length := by
    rw [allTuples_length]
    exact Nat.lt_of_mul_lt_mul_left hsum_lt
  rcases exists_false_of_filter_lt _ _ hlt with ⟨T, hTmem, hgood⟩
  have hTsub : ∀ r ∈ T, r ∈ Ω := by
    have haux : ∀ {t : Nat} {L : List R}, L ∈ allTuples Ω t → ∀ r ∈ L, r ∈ Ω := by
      intro t
      induction t with
      | zero => intro L hL r hr; simp only [allTuples, List.mem_singleton] at hL; subst hL; cases hr
      | succ t ih =>
        intro L hL r hr
        simp only [allTuples, List.mem_flatMap, List.mem_map] at hL
        rcases hL with ⟨a, ha, L', hL', rfl⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ha
        · exact ih hL' r hr'
    exact haux hTmem
  refine ⟨T, allTuples_mem_length Ω hTmem, hTsub, fun x hx => ?_⟩
  have hnotbad : badPred T x = false := by
    apply Classical.byContradiction
    intro hne_f
    have htrue : badPred T x = true := by cases h : badPred T x <;> simp_all
    have hany : inputs.any (fun y => badPred T y) = true :=
      List.any_eq_true.mpr ⟨x, hx, htrue⟩
    rw [hany] at hgood; cases hgood
  have hlt_m : (T.filter (err x)).length < m := by
    apply Classical.byContradiction
    intro hge
    have hle : m ≤ (T.filter (err x)).length := by omega
    have htrue : badPred T x = true := decide_eq_true hle
    rw [htrue] at hnotbad; cases hnotbad
  rw [allTuples_mem_length Ω hTmem]
  omega

/-- **Newman's Theorem on `n`-bit Inputs (`{0, 1}^n × {0, 1}^n`)**:
    Every public-coin protocol with error `≤ 1 / 12` on `{0, 1}^n × {0, 1}^n`
    reduces to a fixed table `T` of `6 * n + 3` public strings (`O(log n)` private
    random bits) with error strictly `< 1 / 3` on *every* input pair `(x, y)`. -/
theorem newmans_theorem_nbit {n : Nat} {R : Type} (Ω : List R) (hne : Ω ≠ [])
    (err : Vec n × Vec n → R → Bool)
    (herr : ∀ x y : Vec n, 12 * (Ω.filter (err (x, y))).length ≤ Ω.length) :
    ∃ T : List R, T.length = 6 * n + 3 ∧
      (∀ r ∈ T, r ∈ Ω) ∧
      ∀ x y : Vec n, 3 * (T.filter (err (x, y))).length < T.length := by
  let inputs : List (Vec n × Vec n) :=
    (allVecs n).flatMap (fun x => (allVecs n).map (fun y => (x, y)))
  have hin_len : inputs.length ≤ 2 ^ (2 * n + 1) := by
    have hlen : inputs.length = (allVecs n).length * (allVecs n).length := by
      apply length_flatMap_const
      intro x _; simp
    rw [hlen, allVecs_length, ← Nat.pow_add]
    have : n + n = 2 * n := by omega
    rw [this]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hnew := newmans_theorem inputs Ω hne err
    (fun p _ => herr p.1 p.2) (m := 2 * n + 1) (by omega) hin_len
  rcases hnew with ⟨T, hTlen, hTsub, hTerr⟩
  refine ⟨T, by omega, hTsub, fun x y => ?_⟩
  apply hTerr (x, y)
  simp only [inputs, List.mem_flatMap, List.mem_map]
  exact ⟨x, mem_allVecs x, y, mem_allVecs y, rfl⟩

#print axioms eq_pub_completeness
#print axioms eq_pub_soundness
#print axioms eq_pub_amplified
#print axioms sum_weight_allTuples
#print axioms chernoff_one_twelfth
#print axioms newmans_theorem
#print axioms newmans_theorem_nbit

end ComplexityTheory.RandomizedCommNewman
