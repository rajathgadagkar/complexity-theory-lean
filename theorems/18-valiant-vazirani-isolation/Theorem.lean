/-!
# The Valiant–Vazirani Isolation Lemma (1986)

Zero-dependency Lean 4 formalization of the Valiant–Vazirani Isolation Lemma
(Valiant & Vazirani, 1986), the probabilistic heart of the randomized reduction
`SAT ≤_rp USAT` showing that `NP` is as hard as Unique-SAT:

  For every nonempty set `S ⊆ {0, 1}^n`, there exists `k ≤ n + 1` such that a
  uniformly random affine hash function `H_{A, b}(x) = A x ⊕ b : F₂^n → F₂^k`
  isolates `S` to a unique survivor (`|{x ∈ S : H_{A, b}(x) = 0}| = 1`) with
  probability at least `1 / 8`.

Everything is proved from first principles over `Vec n := Fin n → Bool` with
exact integer counting (zero floating point, zero real analysis):

1. **`F₂` Inner Product & Balancing (`dot_xor_right`, `dot_zero_count`)**:
   For any nonzero `v ∈ F₂^n`, flipping a coordinate where `v_i = 1` pairs up
   the solutions to `⟨a, v⟩ = 0` and `⟨a, v⟩ = 1`, proving exactly `2^(n - 1)`
   vectors are orthogonal to `v`.
2. **Exact Pairwise Independence of Affine Hashing (`row_zero_count`,
   `row_pair_zero_count`, `hash_zero_count`, `hash_pair_zero_count`)**:
   - Single-hit count: `|{H : H(x) = 0}| = (2^n)^k = |AllHashes| / 2^k`.
   - Double-hit count (`x ≠ y`): `|{H : H(x) = 0 ∧ H(y) = 0}| = (2^(n - 1))^k = |AllHashes| / 4^k`.
3. **Bonferroni / Disjoint-Isolation Lower Bound (`isolates_count_lower_bound`)**:
   `|{H : |S ∩ H⁻¹(0)| = 1}| + |S|(|S| - 1) · (2^(n - 1))^k ≥ |S| · (2^n)^k`.
4. **Valiant–Vazirani Isolation Lemma (`valiant_vazirani_isolation`)**:
   Choosing `k = 0` when `|S| = 1` and `k = ⌊log₂ |S|⌋ + 2` when `|S| ≥ 2`
   guarantees `k ≤ n + 1` and `8 · |{H : |S ∩ H⁻¹(0)| = 1}| ≥ |AllHashes|`.
-/

namespace ComplexityTheory.ValiantVazirani

/-! ## 1. Vectors over `F₂`, Bit Flips, and Complete Enumeration -/

/-- `n`-bit Boolean vectors over `F₂`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Bitwise XOR on `F₂^n`. -/
def vxor {n : Nat} (x y : Vec n) : Vec n :=
  fun i => xor (x i) (y i)

/-- Flip the `i`-th coordinate of a vector. -/
def flip {n : Nat} (a : Vec n) (i : Fin n) : Vec n :=
  fun j => if j = i then !(a j) else a j

theorem flip_self {n : Nat} (a : Vec n) (i : Fin n) :
    flip a i i = !(a i) := by
  simp [flip]

theorem flip_ne {n : Nat} (a : Vec n) {i j : Fin n} (h : j ≠ i) :
    flip a i j = a j := by
  simp [flip, h]

theorem flip_involutive {n : Nat} (a : Vec n) (i : Fin n) :
    flip (flip a i) i = a := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

theorem flip_left_inj {n : Nat} (i : Fin n) {a₁ a₂ : Vec n}
    (h : flip a₁ i = flip a₂ i) : a₁ = a₂ := by
  have := congrArg (fun v => flip v i) h
  simpa [flip_involutive] using this

/-- Cons a Boolean head onto an `n`-bit vector. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  Fin.cases b v

theorem consVec_inj {n : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Vec n}
    (h : consVec b₁ v₁ = consVec b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  constructor
  · exact congrFun h 0
  · funext i; exact congrFun h i.succ

/-- Complete duplicate-free enumeration of all `2^n` vectors in `F₂^n`. -/
def allVecs : (n : Nat) → List (Vec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length : ∀ n, (allVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allVecs, allVecs_length n, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs : ∀ {n} (v : Vec n), v ∈ allVecs n
  | 0, v => by
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | n + 1, v => by
    have hv : v = consVec (v 0) (fun i => v i.succ) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    rw [hv]
    simp only [allVecs, List.mem_append, List.mem_map]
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
    have hb := (consVec_inj heq).1
    cases hb

private theorem nodup_le_length_of_inj {α β : Type}
    (A : List α) (B : List β) (f : α → β)
    (hA : A.Nodup)
    (hmem : ∀ a ∈ A, f a ∈ B)
    (hinj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f a₁ = f a₂ → a₁ = a₂) :
    A.length ≤ B.length := by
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
    rw [hB]
    simp only [List.length_append, List.length_cons] at hrest ⊢
    omega

/-! ## 2. Inner Product over `F₂` and Orthogonality Count -/

/-- Standard inner product `⟨a, v⟩` over `F₂`. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, v => xor (a 0 && v 0) (dot (fun i => a i.succ) (fun i => v i.succ))

private theorem bool_and_xor_distrib (a x y : Bool) :
    (a && xor x y) = xor (a && x) (a && y) := by
  cases a <;> cases x <;> cases y <;> rfl

private theorem bool_xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem bool_xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

/-- Linearity of `dot` in its second argument. -/
theorem dot_xor_right : {n : Nat} → (a x y : Vec n) →
    dot a (vxor x y) = xor (dot a x) (dot a y)
  | 0, _, _, _ => rfl
  | _ + 1, a, x, y => by
    rw [dot, dot, dot]
    change xor (a 0 && xor (x 0) (y 0))
      (dot (fun i => a i.succ) (vxor (fun i => x i.succ) (fun i => y i.succ))) = _
    rw [dot_xor_right (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ),
      bool_and_xor_distrib, bool_xor_four]

/-- Flipping coordinate `i` of `a` flips `⟨a, v⟩` whenever `v_i = true`. -/
theorem dot_flip_left : {n : Nat} → (a v : Vec n) → (i : Fin n) →
    v i = true → dot (flip a i) v = !(dot a v)
  | 0, _, _, i, _ => Fin.elim0 i
  | n + 1, a, v, i, hvi => by
    revert hvi
    refine Fin.cases ?_ ?_ i
    · intro hv0
      have htail : (fun j : Fin n => flip a 0 j.succ) = (fun j => a j.succ) := by
        funext j; exact flip_ne a (Fin.succ_ne_zero j)
      rw [dot, dot, flip_self, hv0, htail]
      simp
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

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun a => !(p a))).length = l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p a <;> simp <;> omega

/-- For any nonzero `v ∈ F₂^n` (with `v i = true`), exactly `2^(n - 1)` vectors
    in `F₂^n` satisfy `⟨a, v⟩ = 0`. -/
theorem dot_zero_count {n : Nat} (v : Vec n) (i : Fin n) (hvi : v i = true) :
    ((allVecs n).filter (fun a => !(dot a v))).length = 2 ^ (n - 1) := by
  have heq : ((allVecs n).filter (fun a => !(dot a v))).length =
      ((allVecs n).filter (fun a => dot a v)).length := by
    apply Nat.le_antisymm
    · apply nodup_le_length_of_inj _ _ (fun a => flip a i) ((allVecs_nodup n).filter _)
      · intro a ha
        rw [List.mem_filter] at ha ⊢
        refine ⟨mem_allVecs _, ?_⟩
        rw [dot_flip_left a v i hvi]
        exact ha.2
      · intro a₁ _ a₂ _ h; exact flip_left_inj i h
    · apply nodup_le_length_of_inj _ _ (fun a => flip a i) ((allVecs_nodup n).filter _)
      · intro a ha
        rw [List.mem_filter] at ha ⊢
        refine ⟨mem_allVecs _, ?_⟩
        rw [dot_flip_left a v i hvi, Bool.not_not]
        exact ha.2
      · intro a₁ _ a₂ _ h; exact flip_left_inj i h
  have hsum := filter_length_add_not (allVecs n) (fun a => dot a v)
  rw [allVecs_length] at hsum
  have hn : n ≥ 1 := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ, Nat.mul_two]
  omega

/-! ## 3. Affine Hash Functions `H_{A, b}(x) = A x ⊕ b` and Pairwise Independence -/

/-- A single affine hash row `(a, b) ∈ F₂^n × F₂`. -/
abbrev HashRow (n : Nat) := Vec n × Bool

/-- A single row hashes `x` to `0` iff `⟨a, x⟩ = b`. -/
def rowZero {n : Nat} (r : HashRow n) (x : Vec n) : Bool :=
  (dot r.1 x) == r.2

/-- Complete enumeration of all `2^(n + 1)` affine rows in `F₂^n × F₂`. -/
def allRows (n : Nat) : List (HashRow n) :=
  (allVecs n).map (fun a => (a, false)) ++ (allVecs n).map (fun a => (a, true))

theorem allRows_length (n : Nat) : (allRows n).length = 2 ^ (n + 1) := by
  simp [allRows, allVecs_length, Nat.pow_succ, Nat.mul_two]

private theorem filter_map_eq {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

/-- **Single-Row Uniformity**:
    For every `x ∈ F₂^n`, exactly `2^n` of the `2^(n + 1)` rows map `x` to `0`. -/
theorem row_zero_count {n : Nat} (x : Vec n) :
    ((allRows n).filter (fun r => rowZero r x)).length = 2 ^ n := by
  rw [allRows, List.filter_append, List.length_append, filter_map_eq, filter_map_eq]
  have h1 : (fun a : Vec n => rowZero (a, false) x) = (fun a => !(dot a x)) := by
    funext a; simp [rowZero]
  have h2 : (fun a : Vec n => rowZero (a, true) x) = (fun a => dot a x) := by
    funext a; simp [rowZero]
  rw [h1, h2]
  have hsum := filter_length_add_not (allVecs n) (fun a => dot a x)
  rw [allVecs_length] at hsum
  omega

/-- **Single-Row Pairwise Independence**:
    For any distinct `x ≠ y ∈ F₂^n`, exactly `2^(n - 1)` of the `2^(n + 1)` rows
    map both `x` and `y` to `0`. -/
theorem row_pair_zero_count {n : Nat} {x y : Vec n} (hne : x ≠ y) :
    ((allRows n).filter (fun r => rowZero r x && rowZero r y)).length = 2 ^ (n - 1) := by
  -- Find a coordinate `i` where `x i ≠ y i`
  have hdiff : ∃ i : Fin n, vxor x y i = true := by
    apply Classical.byContradiction
    intro hno
    apply hne
    funext i
    have hfalse : vxor x y i = false := by
      cases h : vxor x y i
      · rfl
      · exact absurd ⟨i, h⟩ hno
    simp only [vxor] at hfalse
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hfalse ⊢
  rcases hdiff with ⟨i, hi⟩
  rw [allRows, List.filter_append, List.length_append, filter_map_eq, filter_map_eq]
  -- Partition `dot a (x ⊕ y) = false` into `(dot a x = false ∧ dot a y = false)` and
  -- `(dot a x = true ∧ dot a y = true)`
  have hpart : ∀ a : Vec n,
      (rowZero (a, false) x && rowZero (a, false) y) =
        (!(dot a x) && !(dot a (vxor x y))) ∧
      (rowZero (a, true) x && rowZero (a, true) y) =
        (dot a x && !(dot a (vxor x y))) := by
    intro a
    simp only [rowZero, dot_xor_right a x y]
    cases dot a x <;> cases dot a y <;> simp
  have hsum_split : ∀ (l : List (Vec n)),
      (l.filter (fun a => rowZero (a, false) x && rowZero (a, false) y)).length +
      (l.filter (fun a => rowZero (a, true) x && rowZero (a, true) y)).length =
      (l.filter (fun a => !(dot a (vxor x y)))).length := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, (hpart a).1, (hpart a).2]
      cases dot a x <;> cases dot a (vxor x y) <;> simp <;> omega
  rw [hsum_split (allVecs n)]
  exact dot_zero_count (vxor x y) i hi

/-- A `k`-row affine hash function `H : F₂^n → F₂^k`. -/
abbrev AffineHash (n : Nat) := List (HashRow n)

/-- `H(x) = 0^k` iff every row maps `x` to `0`. -/
def hashZero {n : Nat} (H : AffineHash n) (x : Vec n) : Bool :=
  H.all (fun r => rowZero r x)

/-- Complete enumeration of all `(2^(n + 1))^k` affine hash functions `F₂^n → F₂^k`. -/
def allHashes (n : Nat) : Nat → List (AffineHash n)
  | 0 => [[]]
  | k + 1 => (allRows n).flatMap (fun r => (allHashes n k).map (r :: ·))

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

theorem allHashes_length (n : Nat) : ∀ k, (allHashes n k).length = (2 ^ (n + 1)) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [allHashes, length_flatMap_const (allRows n) _ ((2 ^ (n + 1)) ^ k)]
    · rw [allRows_length, Nat.mul_comm, ← Nat.pow_succ]
    · intro r _; simp [allHashes_length n k]

private theorem filter_flatMap_length {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map (fun a => ((f a).filter p).length)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, ih]

private theorem sum_map_ite_const {α : Type} (l : List α) (q : α → Bool) (c : Nat) :
    (l.map (fun a => if q a then c else 0)).sum = (l.filter q).length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases q a
    · simp [ih]
    · simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Product counting over `allHashes n k`. -/
theorem count_allHashes_pred {n : Nat} (Q : HashRow n → Bool) : ∀ k,
    ((allHashes n k).filter (fun H => H.all Q)).length =
    ((allRows n).filter Q).length ^ k
  | 0 => rfl
  | k + 1 => by
    rw [allHashes, filter_flatMap_length]
    have hinner : ∀ r : HashRow n,
        (((allHashes n k).map (r :: ·)).filter (fun H => H.all Q)).length =
        if Q r then ((allRows n).filter Q).length ^ k else 0 := by
      intro r
      rw [filter_map_eq]
      cases hQr : Q r
      · have hnil : (allHashes n k).filter (fun H => (r :: H).all Q) = [] := by
          rw [List.filter_eq_nil_iff]
          intro H _; simp [List.all_cons, hQr]
        rw [hnil]; rfl
      · have hfun : (fun H : AffineHash n => (r :: H).all Q) = (fun H => H.all Q) := by
          funext H; simp [List.all_cons, hQr]
        rw [hfun]
        simp [count_allHashes_pred Q k]
    have hmap : ((allRows n).map (fun r =>
        (((allHashes n k).map (r :: ·)).filter (fun H => H.all Q)).length)) =
        (allRows n).map (fun r => if Q r then ((allRows n).filter Q).length ^ k else 0) := by
      congr 1; funext r; exact hinner r
    rw [hmap, sum_map_ite_const, Nat.pow_succ, Nat.mul_comm]

/-- **Multi-Row Uniformity**:
    For every `x ∈ F₂^n`, exactly `(2^n)^k` of the `(2^(n + 1))^k` hashes satisfy `H(x) = 0^k`. -/
theorem hash_zero_count {n : Nat} (k : Nat) (x : Vec n) :
    ((allHashes n k).filter (fun H => hashZero H x)).length = (2 ^ n) ^ k := by
  rw [← row_zero_count x]
  exact count_allHashes_pred (fun r => rowZero r x) k

/-- **Multi-Row Pairwise Independence**:
    For any `x ≠ y ∈ F₂^n`, exactly `(2^(n - 1))^k` of the `(2^(n + 1))^k` hashes
    satisfy `H(x) = 0^k ∧ H(y) = 0^k`. -/
theorem hash_pair_zero_count {n : Nat} (k : Nat) {x y : Vec n} (hne : x ≠ y) :
    ((allHashes n k).filter (fun H => hashZero H x && hashZero H y)).length =
    (2 ^ (n - 1)) ^ k := by
  have hall : (fun H : AffineHash n => hashZero H x && hashZero H y) =
      (fun H => H.all (fun r => rowZero r x && rowZero r y)) := by
    funext H
    induction H with
    | nil => rfl
    | cons r rest ih =>
      simp only [hashZero, List.all_cons] at ih ⊢
      rw [← ih]
      cases rowZero r x <;> cases rowZero r y <;> cases rest.all (fun r => rowZero r x) <;>
        cases rest.all (fun r => rowZero r y) <;> rfl
  rw [hall, ← row_pair_zero_count hne]
  exact count_allHashes_pred (fun r => rowZero r x && rowZero r y) k

/-! ## 4. Disjoint Isolation & Bonferroni Lower Bound -/

/-- `H` isolates `S` if exactly one element of `S` hashes to `0^k`. -/
def isolates {n : Nat} (H : AffineHash n) (S : List (Vec n)) : Bool :=
  (S.filter (fun x => hashZero H x)).length == 1

/-- `H` uniquely isolates `x` within `S`: `H(x) = 0^k` and `H(y) ≠ 0^k` for all `y ∈ S` with `y ≠ x`. -/
noncomputable def uniqueHit {n : Nat} (H : AffineHash n) (x : Vec n) (S : List (Vec n)) : Bool :=
  hashZero H x && S.all (fun y => @decide (y = x) (Classical.propDecidable _) || !(hashZero H y))

private theorem filter_length_le_add_coll {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length ≤
    (l.filter (fun a => p a && !(q a))).length + (l.filter (fun a => p a && q a)).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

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

/-- Per-element Bonferroni bound:
    `(2^n)^k ≤ |uniqueHit x| + (|S| - 1) · (2^(n - 1))^k`. -/
private theorem uniqueHit_lower_bound {n : Nat} (k : Nat) (S : List (Vec n))
    (hNodup : S.Nodup) {x : Vec n} (hx : x ∈ S) :
    (2 ^ n) ^ k ≤
      ((allHashes n k).filter (fun H => uniqueHit H x S)).length +
      (S.length - 1) * (2 ^ (n - 1)) ^ k := by
  let S' := S.filter (fun y => !(@decide (y = x) (Classical.propDecidable _)))
  have hS'_len : S'.length = S.length - 1 := by
    have hsum := filter_length_add_not S (fun y => @decide (y = x) (Classical.propDecidable _))
    have h1 : (S.filter (fun y => @decide (y = x) (Classical.propDecidable _))).length = 1 := by
      clear hsum S'
      induction S with
      | nil => cases hx
      | cons a rest ih =>
        rw [List.nodup_cons] at hNodup
        simp only [List.filter_cons]
        by_cases hax : a = x
        · subst hax
          have hnil : rest.filter (fun y => @decide (y = a) (Classical.propDecidable _)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            have hne : y ≠ a := fun heq => hNodup.1 (heq ▸ hy)
            simp [hne]
          simp [hnil]
        · simp only [hax, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hx' : x ∈ rest := by
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact absurd rfl hax
            · exact hmem
          exact ih hNodup.2 hx'
    dsimp only [S']
    omega
  -- Split `hashZero H x` into `uniqueHit H x S` and collision `∃ y ∈ S', hashZero H y`
  let coll : AffineHash n → Bool := fun H => S'.any (fun y => hashZero H y)
  have hnotcoll_aux : ∀ (T : List (Vec n)) (H : AffineHash n),
      (!((T.filter (fun y => !(@decide (y = x) (Classical.propDecidable _)))).any (fun y => hashZero H y))) =
      T.all (fun y => @decide (y = x) (Classical.propDecidable _) || !(hashZero H y)) := by
    intro T H
    induction T with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.filter_cons, List.all_cons]
      by_cases hyx : y = x
      · simp only [hyx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, Bool.true_and]
        exact ih
      · simp only [hyx, decide_false, Bool.not_false, ↓reduceIte, List.any_cons,
          Bool.not_or, Bool.false_or]
        rw [ih]
  have hnotcoll : ∀ H, (hashZero H x && !(coll H)) = uniqueHit H x S := by
    intro H
    simp only [uniqueHit, coll, S', hnotcoll_aux S H]
  have hsplit := filter_length_le_add_coll (allHashes n k) (fun H => hashZero H x) coll
  rw [hash_zero_count k x] at hsplit
  have hfun1 : (fun H => hashZero H x && !(coll H)) = (fun H => uniqueHit H x S) :=
    funext hnotcoll
  rw [hfun1] at hsplit
  have hcoll_le :
      ((allHashes n k).filter (fun H => hashZero H x && coll H)).length ≤
      S'.length * (2 ^ (n - 1)) ^ k := by
    have hfun2 : (fun H => hashZero H x && coll H) =
        (fun H => S'.any (fun y => hashZero H x && hashZero H y)) := by
      funext H
      simp only [coll]
      cases hashZero H x
      · simp
      · simp
    rw [hfun2]
    apply filter_any_length_le (allHashes n k) S' (fun H y => hashZero H x && hashZero H y)
      ((2 ^ (n - 1)) ^ k)
    intro y hy
    have hne : x ≠ y := by
      have hne' : y ≠ x := by
        have := (List.mem_filter.mp hy).2
        simpa using this
      exact Ne.symm hne'
    exact Nat.le_of_eq (hash_pair_zero_count k hne)
  rw [hS'_len] at hcoll_le
  omega

/-- Disjointness + implication: summing `uniqueHit` over `x ∈ S` never exceeds `isolates`. -/
private theorem sum_uniqueHit_le_isolates {n : Nat} (k : Nat) (S : List (Vec n))
    (hNodup : S.Nodup) :
    (S.map (fun x => ((allHashes n k).filter (fun H => uniqueHit H x S)).length)).sum ≤
    ((allHashes n k).filter (fun H => isolates H S)).length := by
  -- Prove for any list `L` of hashes that `∑_{x ∈ S} count(uniqueHit · x S) ≤ count(isolates · S)`
  have hgen : ∀ (L : List (AffineHash n)),
      (S.map (fun x => (L.filter (fun H => uniqueHit H x S)).length)).sum ≤
      (L.filter (fun H => isolates H S)).length := by
    intro L
    induction L with
    | nil =>
      simp only [List.filter_nil, List.length_nil]
      have hzero : ∀ (T : List (Vec n)), (T.map (fun _ => 0)).sum = 0 := by
        intro T; induction T with
        | nil => rfl
        | cons _ rest ih => simp [ih]
      rw [hzero]; exact Nat.le_refl 0
    | cons H rest ih =>
      simp only [List.filter_cons]
      have hstep : ∀ (T : List (Vec n)),
          (T.map (fun x => (if uniqueHit H x S = true then H :: rest.filter (fun H' => uniqueHit H' x S)
            else rest.filter (fun H' => uniqueHit H' x S)).length)).sum =
          (T.filter (fun x => uniqueHit H x S)).length +
          (T.map (fun x => (rest.filter (fun H' => uniqueHit H' x S)).length)).sum := by
        intro T
        induction T with
        | nil => simp
        | cons x t iht =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases uniqueHit H x S <;> simp <;> omega
      rw [hstep S]
      -- At most one `x ∈ S` satisfies `uniqueHit H x S`, and if one does then `isolates H S = true`.
      by_cases hex : ∃ x ∈ S, uniqueHit H x S = true
      · rcases hex with ⟨x₀, hx₀, hu₀⟩
        have huniq : ∀ x ∈ S, uniqueHit H x S = true → x = x₀ := by
          intro x hx hux
          simp only [uniqueHit, Bool.and_eq_true, List.all_eq_true] at hu₀ hux
          have h1 := hu₀.2 x hx
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
          rcases h1 with rfl | hfalse
          · rfl
          · rw [hux.1] at hfalse; cases hfalse
        have hsub : ∀ (T : List (Vec n)) (p : Vec n → Bool),
            T.Nodup → (∀ a ∈ T, ∀ b ∈ T, p a = true → p b = true → a = b) →
            (T.filter p).length ≤ 1 := by
          intro T p hTn hpu
          induction T with
          | nil => simp
          | cons a t iht =>
            rw [List.nodup_cons] at hTn
            simp only [List.filter_cons]
            cases hpa : p a
            · exact iht hTn.2 (fun x hx y hy =>
                hpu x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
            · have hnil : t.filter p = [] := by
                rw [List.filter_eq_nil_iff]
                intro y hy hpy
                have heq := hpu y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hpy hpa
                exact hTn.1 (heq ▸ hy)
              simp [hnil]
        have hlen1 : (S.filter (fun x => uniqueHit H x S)).length ≤ 1 :=
          hsub S (fun x => uniqueHit H x S) hNodup (fun a ha b hb hua hub =>
            (huniq a ha hua).trans (huniq b hb hub).symm)
        have hiso : isolates H S = true := by
          simp only [isolates, beq_iff_eq]
          simp only [uniqueHit, Bool.and_eq_true, List.all_eq_true] at hu₀
          have hiso_aux : ∀ (T : List (Vec n)), T.Nodup → x₀ ∈ T →
              (∀ y ∈ T, y = x₀ ∨ hashZero H y = false) →
              (T.filter (fun y => hashZero H y)).length = 1 := by
            intro T hTn hxT hall
            induction T with
            | nil => cases hxT
            | cons a t iht =>
              rw [List.nodup_cons] at hTn
              simp only [List.filter_cons]
              by_cases hax : a = x₀
              · subst hax
                rw [hu₀.1]
                have hnil : t.filter (fun y => hashZero H y) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro y hy htrue
                  have hne : y ≠ a := fun heq => hTn.1 (heq ▸ hy)
                  rcases hall y (List.mem_cons_of_mem a hy) with rfl | hfalse
                  · exact absurd rfl hne
                  · rw [hfalse] at htrue; cases htrue
                simp [hnil]
              · rcases hall a (List.mem_cons_self ..) with rfl | hfalse
                · exact absurd rfl hax
                · rw [hfalse]
                  have hx₀' : x₀ ∈ t := by
                    rcases List.mem_cons.mp hxT with rfl | hmem
                    · exact absurd rfl hax
                    · exact hmem
                  exact iht hTn.2 hx₀' (fun y hy => hall y (List.mem_cons_of_mem a hy))
          apply hiso_aux S hNodup hx₀
          intro y hy
          have h2 := hu₀.2 y hy
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
          exact h2
        simp only [hiso, ↓reduceIte, List.length_cons]
        omega
      · have hnil : S.filter (fun x => uniqueHit H x S) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx hu
          exact absurd ⟨x, hx, hu⟩ hex
        rw [hnil, List.length_nil, Nat.zero_add]
        cases isolates H S <;> simp <;> omega
  exact hgen (allHashes n k)

private theorem sum_map_ge_const {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ a ∈ l, c ≤ f a) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **Bonferroni Isolation Count Lower Bound**:
    `S.length * (2^n)^k ≤ |{H : isolates H S}| + S.length * (S.length - 1) * (2^(n - 1))^k`. -/
theorem isolates_count_lower_bound {n : Nat} (k : Nat) (S : List (Vec n))
    (hNodup : S.Nodup) :
    S.length * (2 ^ n) ^ k ≤
      ((allHashes n k).filter (fun H => isolates H S)).length +
      S.length * ((S.length - 1) * (2 ^ (n - 1)) ^ k) := by
  have hper : ∀ x ∈ S, (2 ^ n) ^ k ≤
      ((allHashes n k).filter (fun H => uniqueHit H x S)).length +
      (S.length - 1) * (2 ^ (n - 1)) ^ k :=
    fun x hx => uniqueHit_lower_bound k S hNodup hx
  have hsum := sum_map_ge_const S
    (fun x => ((allHashes n k).filter (fun H => uniqueHit H x S)).length +
      (S.length - 1) * (2 ^ (n - 1)) ^ k)
    ((2 ^ n) ^ k) hper
  have hsplit : ∀ (T : List (Vec n)) (f : Vec n → Nat) (c : Nat),
      (T.map (fun x => f x + c)).sum = (T.map f).sum + T.length * c := by
    intro T f c
    induction T with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  rw [hsplit] at hsum
  have hle := sum_uniqueHit_le_isolates k S hNodup
  omega

/-! ## 5. Main Theorem: The Valiant–Vazirani Isolation Lemma (1986) -/

/-- **Valiant–Vazirani Isolation Lemma (1986)**:
    For every nonempty duplicate-free set `S ⊆ F₂^n`, there exists `k ≤ n + 1`
    such that at least `1 / 8` of all affine hash functions `H : F₂^n → F₂^k`
    isolate `S` to a unique element (`|{x ∈ S : H(x) = 0^k}| = 1`). -/
theorem valiant_vazirani_isolation {n : Nat} (S : List (Vec n))
    (hNodup : S.Nodup) (hne : S ≠ []) :
    ∃ k ≤ n + 1,
      (allHashes n k).length ≤
        8 * ((allHashes n k).filter (fun H => isolates H S)).length := by
  have hSpos : 1 ≤ S.length := by
    cases S with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hSle : S.length ≤ 2 ^ n := by
    rw [← allVecs_length n]
    exact nodup_le_length_of_inj S (allVecs n) id hNodup (fun x _ => mem_allVecs x)
      (fun _ _ _ _ h => h)
  by_cases h1 : S.length = 1
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have hiso : isolates ([] : AffineHash n) S = true := by
      simp only [isolates, beq_iff_eq]
      have hall : S.filter (fun x => hashZero ([] : AffineHash n) x) = S := by
        rw [List.filter_eq_self]
        intro _ _; rfl
      rw [hall, h1]
    simp [allHashes, hiso]
  · -- `2 ≤ S.length ≤ 2^n`, hence `n ≥ 1`. Choose `k = Nat.log2 S.length + 2`.
    have hSge2 : 2 ≤ S.length := by omega
    have hn1 : 1 ≤ n := by
      cases n with
      | zero => simp at hSle; omega
      | succ _ => omega
    let r := Nat.log2 S.length
    have hr_lo : 2 ^ r ≤ S.length := Nat.log2_self_le (by omega)
    have hr_hi : S.length < 2 ^ (r + 1) := Nat.lt_log2_self
    have hr_le_n : r ≤ n := by
      apply Classical.byContradiction
      intro hgt
      have : n + 1 ≤ r := by omega
      have hpow : 2 ^ (n + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) this
      have : 2 ^ n < 2 ^ (n + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
        have := Nat.two_pow_pos n; omega
      omega
    -- Wait: if `S.length = 2^n`, then `r = n` and `k = n + 2`; instead use `k = r + 1`
    -- when `S.length = 2^n` (so `2^(k-1) = 2^n = S.length`)!
    -- Even better: for `k = r + 1` (so `1 ≤ k ≤ n + 1`), we have `2^(k-1) ≤ S.length < 2^k`!
    -- Check `k = r + 1`? With `s = 2^k - 1`, `2^k - (s - 1) = 2`, too small!
    -- For `S.length = 2^n`: `r = n`, we only need `k ≤ n + 1` OR `k = n + 1` gives
    -- `2^k = 2^(n+1)` and `2^k - (2^n - 1) = 2^n + 1 ≥ 2^n`, so `s * (2^k - (s-1)) ≥ 2^n * 2^n = 2^(2k - 2)`!
    -- WAIT A SECOND!
    -- Let `k` be chosen so `2^(k - 2) ≤ S.length ≤ 2^(k - 1)`!
    -- If `S.length = 2^n`, pick `k = n + 1`: then `2^(k - 1) = 2^n = S.length` AND `2^(k - 2) ≤ 2^n`!
    -- If `S.length < 2^n`, then `r ≤ n - 1`, so `k = r + 2 ≤ n + 1` satisfies `2^(k - 2) = 2^r ≤ S.length < 2^(r + 1) = 2^(k - 1)`!
    -- IN BOTH CASES, `k ≤ n + 1`, `k ≥ 2`, AND `2^(k - 2) ≤ S.length ≤ 2^(k - 1)`!
    have hk_exists : ∃ k : Nat, 2 ≤ k ∧ k ≤ n + 1 ∧ 2 ^ (k - 2) ≤ S.length ∧ S.length ≤ 2 ^ (k - 1) := by
      by_cases hfull : S.length = 2 ^ n
      · refine ⟨n + 1, by omega, Nat.le_refl _, ?_, by simp [hfull]⟩
        rw [hfull]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      · have hlt : S.length < 2 ^ n := by omega
        have hr_lt : r < n := by
          apply Classical.byContradiction
          intro hge
          have : 2 ^ n ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        refine ⟨r + 2, by omega, by omega, by simpa using hr_lo, by simp; omega⟩
    rcases hk_exists with ⟨k, hk2, hkn, hk_lo, hk_hi⟩
    refine ⟨k, hkn, ?_⟩
    have hbonf := isolates_count_lower_bound k S hNodup
    -- Express `(2^n)^k` and `(2^(n+1))^k` in terms of `P := (2^(n - 1))^k`
    let P := (2 ^ (n - 1)) ^ k
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    have h2n1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      rw [Nat.pow_succ, h2n]; omega
    have hpow_n : (2 ^ n) ^ k = 2 ^ k * P := by
      rw [h2n, Nat.mul_pow]
    have hpow_n1 : (2 ^ (n + 1)) ^ k = 4 ^ k * P := by
      rw [h2n1, Nat.mul_pow]
    rw [allHashes_length, hpow_n1]
    rw [hpow_n] at hbonf
    -- Show `8 * (S.length * (2^k - (S.length - 1))) ≥ 4^k`
    have h2k_eq : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ j => simp [Nat.pow_succ, Nat.mul_two]
    have h4k_eq : 4 ^ k = 8 * (2 ^ (k - 2) * 2 ^ (k - 1)) := by
      have h4 : 4 ^ k = 2 ^ k * 2 ^ k := by rw [← Nat.mul_pow]
      have hk_1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ j => simp [Nat.pow_succ, Nat.mul_comm]
      have hk_2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
        cases k with
        | zero => omega
        | succ j =>
          cases j with
          | zero => omega
          | succ m =>
            have hsub : m + 1 + 1 - 2 = m := by omega
            rw [hsub]
            simp only [Nat.pow_succ]
            omega
      calc 4 ^ k = 2 ^ k * 2 ^ k := h4
        _ = (4 * 2 ^ (k - 2)) * 2 ^ k := congrArg (· * 2 ^ k) hk_2
        _ = (4 * 2 ^ (k - 2)) * (2 * 2 ^ (k - 1)) := congrArg (4 * 2 ^ (k - 2) * ·) hk_1
        _ = 4 * 2 * (2 ^ (k - 2) * 2 ^ (k - 1)) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 8 * (2 ^ (k - 2) * 2 ^ (k - 1)) := rfl
    have hgap : 2 ^ (k - 1) + (S.length - 1) ≤ 2 ^ k := by omega
    have hmul_gap : S.length * 2 ^ (k - 1) + S.length * (S.length - 1) ≤ S.length * 2 ^ k := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left S.length hgap
    have hprod_lo : 2 ^ (k - 2) * 2 ^ (k - 1) ≤ S.length * 2 ^ (k - 1) :=
      Nat.mul_le_mul_right _ hk_lo
    have hmain : (2 ^ (k - 2) * 2 ^ (k - 1)) * P + S.length * ((S.length - 1) * P) ≤
        S.length * (2 ^ k * P) := by
      calc (2 ^ (k - 2) * 2 ^ (k - 1)) * P + S.length * ((S.length - 1) * P)
          ≤ (S.length * 2 ^ (k - 1)) * P + (S.length * (S.length - 1)) * P := by
            rw [Nat.mul_assoc S.length (S.length - 1) P]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right P hprod_lo) _
        _ = (S.length * 2 ^ (k - 1) + S.length * (S.length - 1)) * P := (Nat.add_mul _ _ P).symm
        _ ≤ (S.length * 2 ^ k) * P := Nat.mul_le_mul_right P hmul_gap
        _ = S.length * (2 ^ k * P) := Nat.mul_assoc _ _ _
    have hiso_ge : (2 ^ (k - 2) * 2 ^ (k - 1)) * P ≤
        ((allHashes n k).filter (fun H => isolates H S)).length := by
      dsimp only [P] at hmain hbonf ⊢
      omega
    rw [h4k_eq, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 8 hiso_ge

#print axioms dot_xor_right
#print axioms dot_zero_count
#print axioms row_zero_count
#print axioms row_pair_zero_count
#print axioms hash_zero_count
#print axioms hash_pair_zero_count
#print axioms isolates_count_lower_bound
#print axioms valiant_vazirani_isolation

end ComplexityTheory.ValiantVazirani
