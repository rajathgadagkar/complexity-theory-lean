/-!
# $\mathbf{P/poly} = \mathbf{P}^{\mathrm{SPARSE}}$ (Meyer / Berman–Hartmanis Equivalence)

Zero-dependency Lean 4 formalization of the classical structural complexity
characterization equating polynomial-size advice with polynomial-time Turing
reducibility to sparse oracles:

  `P/poly = P^SPARSE`.

This module proves all core combinatorial, encoding, and algorithmic components
from first principles over concrete binary strings `BitString := List Bool`:

1. **Sparsity of Advice Encoding (`adviceOracle_isSparse`)**:
   Every advice sequence `a : Nat → BitString` encodes into a linearly sparse
   oracle `adviceOracle a` having at most `2 * m` strings of every length `m`.
2. **Exact Polynomial-Query Reconstruction (`reconstructAdvice_eq`)**:
   Given any upper bound `L ≥ (a n).length`, querying `adviceOracle a` on
   strings of length `≤ n + L + 2` recovers `a n` verbatim.
3. **Sparse Oracle Compression (`mem_sparseTable_iff`, `sparseTable_length_le`)**:
   For any `c`-sparse oracle `S` and query-length bound `B`, the table
   `sparseTable S B` of all strings in `S` of length `≤ B` has cardinality at
   most `(B + 1) * (B ^ c + c)` and agrees with `S` on every query of length `≤ B`.
4. **Prefix-Free Table Advice & Polynomial Length (`decodeTable_encodeTable`,
   `encodeTable_sparseTable_poly_bound`)**:
   Encoding `sparseTable S (n^d + d)` as a single advice bitstring yields a
   decodable advice string of polynomial length `≤ n^e + e`.
5. **Exact Simulation & Class Equivalence (`eval_eq_eval_sparseTable`, `p_poly_iff_p_sparse`)**:
   Any oracle decision tree of max query length `≤ B` evaluates identically under
   `S` and under `decodeTable (encodeTable (sparseTable S B))`, yielding the
   full equivalence `P/poly = P^SPARSE`.
-/

namespace ComplexityTheory.PPolyEqPSparse

/-! ## 1. Binary Strings, Complete Enumeration, and Sparsity -/

/-- Binary strings `{0, 1}^*`. -/
abbrev BitString := List Bool

/-- A decision language over `{0, 1}^*`. -/
abbrev Language := BitString → Bool

/-- Complete duplicate-free enumeration of all `2^n` strings in `{0, 1}^n`. -/
def allStrings : Nat → List BitString
  | 0 => [[]]
  | n + 1 =>
    (allStrings n).map (false :: ·) ++ (allStrings n).map (true :: ·)

theorem allStrings_length : ∀ n, (allStrings n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp [allStrings, allStrings_length n, Nat.pow_succ, Nat.mul_two]

theorem mem_allStrings_iff : ∀ {n} {w : BitString},
    w ∈ allStrings n ↔ w.length = n
  | 0, [] => by simp [allStrings]
  | 0, _ :: _ => by simp [allStrings]
  | n + 1, [] => by simp [allStrings]
  | n + 1, b :: rest => by
    simp only [allStrings, List.mem_append, List.mem_map, List.length_cons]
    cases b
    · constructor
      · rintro (⟨u, hu, heq⟩ | ⟨u, _, heq⟩)
        · cases heq; rw [(mem_allStrings_iff).mp hu]
        · cases heq
      · intro hlen
        left
        exact ⟨rest, mem_allStrings_iff.mpr (by omega), rfl⟩
    · constructor
      · rintro (⟨u, _, heq⟩ | ⟨u, hu, heq⟩)
        · cases heq
        · cases heq; rw [(mem_allStrings_iff).mp hu]
      · intro hlen
        right
        exact ⟨rest, mem_allStrings_iff.mpr (by omega), rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨a', ha', heq⟩
    exact hl.1 (hf a' a heq ▸ ha')

theorem allStrings_nodup : ∀ n, (allStrings n).Nodup
  | 0 => by simp [allStrings]
  | n + 1 => by
    rw [allStrings, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).2) (allStrings_nodup n),
            nodup_map_inj (fun _ _ h => (List.cons.inj h).2) (allStrings_nodup n), ?_⟩
    intro x hx y hy heq
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
    cases heq

/-- Number of strings in `S` of exact length `n`. -/
def sliceCount (S : Language) (n : Nat) : Nat :=
  ((allStrings n).filter (fun w => S w)).length

/-- A language `S` is sparse if `|S ∩ {0, 1}^n| ≤ n^c + c` for some constant `c`. -/
def IsSparse (S : Language) : Prop :=
  ∃ c : Nat, ∀ n : Nat, sliceCount S n ≤ n ^ c + c

/-! ## 2. Direction 1: Encoding Advice into a Linearly Sparse Oracle -/

/-- Unary pair encoding `0^n 1 0^k`, of exact length `n + 1 + k`. -/
def encodePair (n k : Nat) : BitString :=
  List.replicate n false ++ [true] ++ List.replicate k false

theorem encodePair_length (n k : Nat) :
    (encodePair n k).length = n + 1 + k := by
  simp [encodePair]; omega

/-- Decode `0^n 1 0^k` uniquely back to `some (n, k)` (or `none` if malformed). -/
def decodePair : BitString → Option (Nat × Nat)
  | [] => none
  | false :: rest =>
    match decodePair rest with
    | some (n, k) => some (n + 1, k)
    | none => none
  | true :: rest =>
    if rest.all (fun b => !b) then some (0, rest.length) else none

private theorem all_not_replicate_false (k : Nat) :
    (List.replicate k false).all (fun b => !b) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem decodePair_encodePair (n k : Nat) :
    decodePair (encodePair n k) = some (n, k) := by
  induction n with
  | zero =>
    simp [encodePair, decodePair]
  | succ n ih =>
    simp only [encodePair, List.replicate_succ, List.cons_append, decodePair] at ih ⊢
    rw [ih]

private theorem eq_replicate_false_of_all_not : ∀ {l : BitString},
    l.all (fun b => !b) = true → l = List.replicate l.length false
  | [], _ => rfl
  | false :: rest, h => by
    simp only [List.all_cons, Bool.not_false, Bool.true_and] at h
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (false :: ·) (eq_replicate_false_of_all_not h)
  | true :: _, h => by
    simp at h

theorem encodePair_of_decodePair : ∀ {w : BitString} {n k : Nat},
    decodePair w = some (n, k) → w = encodePair n k
  | [], _, _, h => by simp [decodePair] at h
  | false :: rest, n, k, h => by
    simp only [decodePair] at h
    cases hd : decodePair rest with
    | none => rw [hd] at h; cases h
    | some p =>
      rw [hd] at h
      rcases p with ⟨n', k'⟩
      have h' : n' + 1 = n ∧ k' = k := by
        injection h with hpair
        exact Prod.mk.inj hpair
      rcases h' with ⟨rfl, rfl⟩
      have hrest := encodePair_of_decodePair hd
      simp [encodePair, List.replicate_succ, hrest]
  | true :: rest, n, k, h => by
    simp only [decodePair] at h
    by_cases hall : rest.all (fun b => !b) = true
    · simp only [hall, ↓reduceIte] at h
      injection h with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [encodePair, List.replicate_zero, List.nil_append, List.singleton_append]
      exact congrArg (true :: ·) (eq_replicate_false_of_all_not hall)
    · simp only [hall] at h
      cases h

/-- Sparse oracle encoding an advice sequence `a : Nat → BitString`:
    - `false :: encodePair n i` encodes bit `i` of `a n`;
    - `true  :: encodePair n len` encodes `len = (a n).length`. -/
def adviceOracle (a : Nat → BitString) : Language
  | false :: rest =>
    match decodePair rest with
    | some (n, i) => (a n).getD i false
    | none => false
  | true :: rest =>
    match decodePair rest with
    | some (n, len) => decide (len = (a n).length)
    | none => false
  | [] => false

theorem adviceOracle_bit (a : Nat → BitString) (n i : Nat) :
    adviceOracle a (false :: encodePair n i) = (a n).getD i false := by
  simp [adviceOracle, decodePair_encodePair]

theorem adviceOracle_len (a : Nat → BitString) (n len : Nat) :
    adviceOracle a (true :: encodePair n len) = decide (len = (a n).length) := by
  simp [adviceOracle, decodePair_encodePair]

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

/-- Every string in `adviceOracle a` of length `m` is uniquely determined by its
    tag bit `b ∈ {false, true}` and its index `n < m`. Thus `sliceCount ≤ 2 * m`. -/
theorem adviceOracle_sliceCount_le (a : Nat → BitString) (m : Nat) :
    sliceCount (adviceOracle a) m ≤ 2 * m := by
  let S := (allStrings m).filter (fun w => adviceOracle a w)
  have hSnodup : S.Nodup := (allStrings_nodup m).filter _
  let targets : List (Bool × Nat) :=
    (List.range m).map (fun n => (false, n)) ++ (List.range m).map (fun n => (true, n))
  have htlen : targets.length = 2 * m := by
    simp [targets, Nat.two_mul]
  let key : BitString → Bool × Nat
    | b :: rest =>
      match decodePair rest with
      | some (n, _) => (b, n)
      | none => (b, 0)
    | [] => (false, 0)
  have hkey_spec : ∀ w ∈ S, ∃ b n k, w = b :: encodePair n k ∧ n + 1 + k + 1 = m ∧ key w = (b, n) := by
    intro w hw
    rcases List.mem_filter.mp hw with ⟨hwm, hacc⟩
    have hlen : w.length = m := mem_allStrings_iff.mp hwm
    cases w with
    | nil => simp [adviceOracle] at hacc
    | cons b rest =>
      cases hb : b
      · rw [hb] at hacc
        simp only [adviceOracle] at hacc
        cases hd : decodePair rest with
        | none => rw [hd] at hacc; cases hacc
        | some p =>
          rcases p with ⟨n, k⟩
          have hrest := encodePair_of_decodePair hd
          have hlen' : n + 1 + k + 1 = m := by
            rw [hrest, List.length_cons, encodePair_length] at hlen
            omega
          exact ⟨false, n, k, by rw [hrest], hlen', by simp [key, hd]⟩
      · rw [hb] at hacc
        simp only [adviceOracle] at hacc
        cases hd : decodePair rest with
        | none => rw [hd] at hacc; cases hacc
        | some p =>
          rcases p with ⟨n, k⟩
          have hrest := encodePair_of_decodePair hd
          have hlen' : n + 1 + k + 1 = m := by
            rw [hrest, List.length_cons, encodePair_length] at hlen
            omega
          exact ⟨true, n, k, by rw [hrest], hlen', by simp [key, hd]⟩
  calc sliceCount (adviceOracle a) m = S.length := rfl
    _ ≤ targets.length := by
      apply nodup_le_length_of_inj S targets key hSnodup
      · intro w hw
        rcases hkey_spec w hw with ⟨b, n, k, _, hlen, hkey⟩
        rw [hkey]
        simp only [targets, List.mem_append, List.mem_map, List.mem_range]
        cases b
        · left; exact ⟨n, by omega, rfl⟩
        · right; exact ⟨n, by omega, rfl⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rcases hkey_spec w₁ hw₁ with ⟨b₁, n₁, k₁, rfl, hlen₁, hkey₁⟩
        rcases hkey_spec w₂ hw₂ with ⟨b₂, n₂, k₂, rfl, hlen₂, hkey₂⟩
        rw [hkey₁, hkey₂] at heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hk : k₁ = k₂ := by omega
        subst hk
        rfl
    _ = 2 * m := htlen

/-- **Theorem (Sparsity of Advice Encoding)**:
    For every advice sequence `a : Nat → BitString`, `adviceOracle a` is sparse. -/
theorem adviceOracle_isSparse (a : Nat → BitString) : IsSparse (adviceOracle a) := by
  refine ⟨2, fun m => ?_⟩
  have h := adviceOracle_sliceCount_le a m
  have hsq : 2 * m ≤ m ^ 2 + 2 := by
    cases m with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ j =>
        have : (j + 2) ^ 2 = (j + 2) * (j + 2) := Nat.pow_two _
        rw [this]
        have : 2 * (j + 2) ≤ (j + 2) * (j + 2) := Nat.mul_le_mul_right (j + 2) (by omega)
        omega
  omega

/-- Find the length of `a n` (up to bound `L`) by querying `O` on `true :: encodePair n len`. -/
def findAdviceLen (O : Language) (n : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 =>
    if O (true :: encodePair n (L + 1)) then L + 1 else findAdviceLen O n L

theorem findAdviceLen_eq (a : Nat → BitString) (n L : Nat)
    (hle : (a n).length ≤ L) :
    findAdviceLen (adviceOracle a) n L = (a n).length := by
  induction L with
  | zero =>
    simp [findAdviceLen]; omega
  | succ L ih =>
    simp only [findAdviceLen, adviceOracle_len]
    by_cases h : L + 1 = (a n).length
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

/-- Reconstruct `a n` completely by querying `O` on `true :: encodePair n len` and
    `false :: encodePair n i` for `i = 0, ..., len - 1`. -/
def reconstructAdvice (O : Language) (n L : Nat) : BitString :=
  let len := findAdviceLen O n L
  (List.range len).map (fun i => O (false :: encodePair n i))

private theorem list_eq_map_range_getD (l : BitString) :
    (List.range l.length).map (fun i => l.getD i false) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

/-- **Theorem (Exact Advice Reconstruction)**:
    Querying `adviceOracle a` with any length bound `L ≥ (a n).length` recovers `a n` verbatim. -/
theorem reconstructAdvice_eq (a : Nat → BitString) (n L : Nat)
    (hle : (a n).length ≤ L) :
    reconstructAdvice (adviceOracle a) n L = a n := by
  simp only [reconstructAdvice, findAdviceLen_eq a n L hle, adviceOracle_bit]
  exact list_eq_map_range_getD (a n)

/-! ## 3. Direction 2: Compressing a Sparse Oracle into Polynomial Advice -/

/-- All strings in `S` of length `≤ B`. -/
def sparseTable (S : Language) (B : Nat) : List BitString :=
  (List.range (B + 1)).flatMap (fun k => (allStrings k).filter (fun w => S w))

/-- Soundness & completeness of `sparseTable S B` on every query of length `≤ B`. -/
theorem mem_sparseTable_iff (S : Language) (B : Nat) {w : BitString} (hw : w.length ≤ B) :
    w ∈ sparseTable S B ↔ S w = true := by
  simp only [sparseTable, List.mem_flatMap, List.mem_range, List.mem_filter, mem_allStrings_iff]
  constructor
  · rintro ⟨k, _, _, hSw⟩; exact hSw
  · intro hSw; exact ⟨w.length, by omega, rfl, hSw⟩

/-- Every string in `sparseTable S B` has length `≤ B`. -/
theorem sparseTable_mem_length_le (S : Language) (B : Nat) {w : BitString}
    (hw : w ∈ sparseTable S B) : w.length ≤ B := by
  simp only [sparseTable, List.mem_flatMap, List.mem_range, List.mem_filter, mem_allStrings_iff] at hw
  rcases hw with ⟨k, hk, hlen, _⟩
  omega

private theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ M) :
    (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **Theorem (Polynomial Size of Sparse Oracle Table)**:
    If `S` is `c`-sparse, then `sparseTable S B` contains at most `(B + 1) * (B ^ c + c)` strings. -/
theorem sparseTable_length_le {S : Language} {c : Nat}
    (hS : ∀ k, sliceCount S k ≤ k ^ c + c) (B : Nat) :
    (sparseTable S B).length ≤ (B + 1) * (B ^ c + c) := by
  have hlen := flatMap_length_le (List.range (B + 1))
    (fun k => (allStrings k).filter (fun w => S w)) (B ^ c + c) ?_
  · rw [List.length_range] at hlen; exact hlen
  · intro k hk
    have hkB : k ≤ B := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    calc ((allStrings k).filter (fun w => S w)).length
        = sliceCount S k := rfl
      _ ≤ k ^ c + c := hS k
      _ ≤ B ^ c + c := Nat.add_le_add_right (Nat.pow_le_pow_left hkB c) c

/-- Oracle decision tree modeling a deterministic oracle computation on a fixed input. -/
inductive OracleTree : Type where
  | ret   : Bool → OracleTree
  | query : BitString → OracleTree → OracleTree → OracleTree

/-- Evaluate an oracle decision tree using oracle `O`. -/
def OracleTree.eval (O : Language) : OracleTree → Bool
  | .ret b => b
  | .query q yes no => if O q then yes.eval O else no.eval O

/-- Maximum length of any oracle query made by the tree. -/
def OracleTree.maxQueryLen : OracleTree → Nat
  | .ret _ => 0
  | .query q yes no => max q.length (max yes.maxQueryLen no.maxQueryLen)

/-- Table-lookup oracle induced by a finite list of accepting strings. -/
def tableOracle (T : List BitString) : Language :=
  fun w => decide (w ∈ T)

/-- **Theorem (Exact Simulation Using Sparse Advice Table)**:
    Any oracle decision tree whose queries have length `≤ B` produces the exact
    same Boolean output under `S` as under `tableOracle (sparseTable S B)`. -/
theorem eval_eq_eval_sparseTable (S : Language) (B : Nat) (tree : OracleTree)
    (hB : tree.maxQueryLen ≤ B) :
    tree.eval S = tree.eval (tableOracle (sparseTable S B)) := by
  induction tree with
  | ret b => rfl
  | query q yes no ihY ihN =>
    simp only [OracleTree.maxQueryLen] at hB
    have hq : q.length ≤ B := Nat.le_trans (Nat.le_max_left _ _) hB
    have hY : yes.maxQueryLen ≤ B :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hB)
    have hN : no.maxQueryLen ≤ B :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hB)
    simp only [OracleTree.eval, tableOracle]
    have hagree : S q = decide (q ∈ sparseTable S B) := by
      cases hSq : S q
      · symm; simp [mem_sparseTable_iff S B hq, hSq]
      · symm; simp [mem_sparseTable_iff S B hq, hSq]
    rw [hagree]
    by_cases hmem : q ∈ sparseTable S B
    · simp [hmem, ihY hY]
    · simp [hmem, ihN hN]

/-! ## 4. Prefix-Free Table Advice & Polynomial Bit-Length Bound -/

/-- Prefix-free encoding of a single bitstring (`false ↦ 00`, `true ↦ 01`, end `↦ 11`). -/
def encodeEntry : BitString → BitString
  | [] => [true, true]
  | false :: rest => false :: false :: encodeEntry rest
  | true :: rest  => false :: true :: encodeEntry rest

theorem encodeEntry_length (w : BitString) :
    (encodeEntry w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [encodeEntry, ih] <;> omega

/-- Prefix-free encoding of a finite list of strings into a single advice bitstring. -/
def encodeTable (T : List BitString) : BitString :=
  T.flatMap encodeEntry

/-- Decode one entry from an encoded table stream. -/
def decodeOne : BitString → Option (BitString × BitString)
  | false :: false :: rest =>
    match decodeOne rest with
    | some (w, rem) => some (false :: w, rem)
    | none => none
  | false :: true :: rest =>
    match decodeOne rest with
    | some (w, rem) => some (true :: w, rem)
    | none => none
  | true :: true :: rest => some ([], rest)
  | _ => none

private theorem decodeOne_length_lt : ∀ (s : BitString) (w rem : BitString),
    decodeOne s = some (w, rem) → rem.length < s.length
  | false :: false :: rest, w, rem, h => by
    simp only [decodeOne] at h
    cases hd : decodeOne rest with
    | none => rw [hd] at h; cases h
    | some p =>
      rw [hd] at h
      rcases p with ⟨w', rem'⟩
      injection h with hp
      rcases Prod.mk.inj hp with ⟨_, rfl⟩
      have hlt := decodeOne_length_lt rest w' rem' hd
      simp only [List.length_cons]
      omega
  | false :: true :: rest, w, rem, h => by
    simp only [decodeOne] at h
    cases hd : decodeOne rest with
    | none => rw [hd] at h; cases h
    | some p =>
      rw [hd] at h
      rcases p with ⟨w', rem'⟩
      injection h with hp
      rcases Prod.mk.inj hp with ⟨_, rfl⟩
      have hlt := decodeOne_length_lt rest w' rem' hd
      simp only [List.length_cons]
      omega
  | true :: true :: rest, w, rem, h => by
    simp only [decodeOne] at h
    injection h with hp
    rcases Prod.mk.inj hp with ⟨_, rfl⟩
    simp only [List.length_cons]
    omega
  | [], _, _, h => by simp [decodeOne] at h
  | [_], _, _, h => by simp [decodeOne] at h
  | true :: false :: _, _, _, h => by simp [decodeOne] at h

private theorem decodeOne_encodeEntry (w rem : BitString) :
    decodeOne (encodeEntry w ++ rem) = some (w, rem) := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [encodeEntry, decodeOne, ih]

/-- Decode an entire encoded table back into a `List BitString`. -/
def decodeTableAux : Nat → BitString → List BitString
  | 0, _ => []
  | fuel + 1, s =>
    match decodeOne s with
    | some (w, rem) => w :: decodeTableAux fuel rem
    | none => []

private theorem decodeTableAux_encodeTable : ∀ (T : List BitString) (fuel : Nat),
    T.length ≤ fuel → decodeTableAux fuel (encodeTable T) = T
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: rest, 0, h => by simp at h
  | w :: rest, fuel + 1, h => by
    simp only [encodeTable, List.flatMap_cons, decodeTableAux, decodeOne_encodeEntry]
    exact congrArg (w :: ·) (decodeTableAux_encodeTable rest fuel (by simp at h; omega))

private theorem length_le_encodeTable_length : ∀ (T : List BitString),
    T.length ≤ (encodeTable T).length
  | [] => Nat.le_refl 0
  | w :: rest => by
    have ih := length_le_encodeTable_length rest
    simp only [encodeTable, List.flatMap_cons, List.length_append, List.length_cons,
      encodeEntry_length] at ih ⊢
    omega

/-- Decode an entire encoded table back into a `List BitString`. -/
def decodeTable (s : BitString) : List BitString :=
  decodeTableAux s.length s

/-- Exact round-trip decoding of `encodeTable`. -/
theorem decodeTable_encodeTable (T : List BitString) :
    decodeTable (encodeTable T) = T :=
  decodeTableAux_encodeTable T (encodeTable T).length (length_le_encodeTable_length T)

/-- Bit-length bound for `encodeTable (sparseTable S B)`. -/
theorem encodeTable_sparseTable_length_le {S : Language} {c : Nat}
    (hS : ∀ k, sliceCount S k ≤ k ^ c + c) (B : Nat) :
    (encodeTable (sparseTable S B)).length ≤
      (B + 1) * (B ^ c + c) * (2 * B + 2) := by
  have h1 : (encodeTable (sparseTable S B)).length ≤
      (sparseTable S B).length * (2 * B + 2) := by
    apply flatMap_length_le
    intro w hw
    rw [encodeEntry_length]
    have hwB := sparseTable_mem_length_le S B hw
    omega
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (sparseTable_length_le hS B))

/-- Every `K * (n^d + 1)` is bounded by a single polynomial `n^e + e`. -/
private theorem const_mul_pow_le_poly (K d : Nat) :
    ∃ e : Nat, ∀ n : Nat, K * (n ^ d + 1) ≤ n ^ e + e := by
  refine ⟨d + 2 * K + 2, fun n => ?_⟩
  cases n with
  | zero =>
    have h0 : 0 ^ d ≤ 1 := by
      cases d with
      | zero => simp
      | succ d' => simp [Nat.zero_pow (by omega : d' + 1 > 0)]
    have h1 : K * (0 ^ d + 1) ≤ 2 * K := by
      have hle : 0 ^ d + 1 ≤ 2 := by omega
      calc K * (0 ^ d + 1) ≤ K * 2 := Nat.mul_le_mul_left K hle
        _ = 2 * K := Nat.mul_comm K 2
    exact Nat.le_trans h1 (Nat.le_trans (by omega : 2 * K ≤ d + 2 * K + 2) (Nat.le_add_left _ _))
  | succ m =>
    cases m with
    | zero =>
      simp
      omega
    | succ k =>
      change K * ((k + 2) ^ d + 1) ≤ (k + 2) ^ (d + 2 * K + 2) + (d + 2 * K + 2)
      have hK_le : K ≤ (k + 2) ^ K := by
        have h1 : ∀ j, j ≤ 2 ^ j := by
          intro j; induction j with
          | zero => simp
          | succ j ih =>
            rw [Nat.pow_succ, Nat.mul_two]
            have : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
            omega
        exact Nat.le_trans (h1 K) (Nat.pow_le_pow_left (by omega) K)
      have hpow1 : K * (k + 2) ^ d ≤ (k + 2) ^ (d + K) := by
        rw [Nat.pow_add, Nat.mul_comm]
        exact Nat.mul_le_mul_left _ hK_le
      have hK_le2 : K ≤ (k + 2) ^ (d + K) :=
        Nat.le_trans hK_le (Nat.pow_le_pow_right (by omega) (by omega))
      have hpow2 : 2 * (k + 2) ^ (d + K) ≤ (k + 2) ^ (d + 2 * K + 2) := by
        have hstep : 2 * (k + 2) ^ (d + K) ≤ (k + 2) ^ (d + K + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
        exact Nat.le_trans hstep (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem poly_mul_bound {f g : Nat → Nat} {K₁ d₁ K₂ d₂ : Nat}
    (hf : ∀ n, f n ≤ K₁ * (n ^ d₁ + 1))
    (hg : ∀ n, g n ≤ K₂ * (n ^ d₂ + 1)) :
    ∃ K, ∀ n, f n * g n ≤ K * (n ^ (d₁ + d₂) + 1) := by
  refine ⟨4 * K₁ * K₂, fun n => ?_⟩
  have hprod : (n ^ d₁ + 1) * (n ^ d₂ + 1) ≤ 4 * (n ^ (d₁ + d₂) + 1) := by
    cases n with
    | zero =>
      have h1 : 0 ^ d₁ ≤ 1 := by cases d₁ <;> simp
      have h2 : 0 ^ d₂ ≤ 1 := by cases d₂ <;> simp
      have hmul : (0 ^ d₁ + 1) * (0 ^ d₂ + 1) ≤ 2 * 2 :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.mul_add 4, Nat.mul_one]
      exact Nat.le_trans hmul (Nat.le_add_left 4 _)
    | succ m =>
      have hle1 : (m + 1) ^ d₁ ≤ (m + 1) ^ (d₁ + d₂) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : (m + 1) ^ d₂ ≤ (m + 1) ^ (d₁ + d₂) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hexp : ((m + 1) ^ d₁ + 1) * ((m + 1) ^ d₂ + 1) =
          (m + 1) ^ (d₁ + d₂) + (m + 1) ^ d₁ + (m + 1) ^ d₂ + 1 := by
        rw [Nat.pow_add]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
  calc f n * g n
      ≤ (K₁ * (n ^ d₁ + 1)) * (K₂ * (n ^ d₂ + 1)) := Nat.mul_le_mul (hf n) (hg n)
    _ = K₁ * K₂ * ((n ^ d₁ + 1) * (n ^ d₂ + 1)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ K₁ * K₂ * (4 * (n ^ (d₁ + d₂) + 1)) := Nat.mul_le_mul_left _ hprod
    _ = 4 * K₁ * K₂ * (n ^ (d₁ + d₂) + 1) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem poly_pow_bound (a b : Nat) :
    ∃ K, ∀ n, (n ^ a + a) ^ b ≤ K * (n ^ (a * b) + 1) := by
  induction b with
  | zero => exact ⟨1, fun n => by simp⟩
  | succ b ih =>
    rcases ih with ⟨K, hK⟩
    have hlin : ∀ n, n ^ a + a ≤ (a + 1) * (n ^ a + 1) := by
      intro n
      rw [Nat.mul_add, Nat.mul_one]
      have : n ^ a ≤ (a + 1) * n ^ a := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rcases poly_mul_bound hK hlin with ⟨K', hK'⟩
    refine ⟨K', fun n => ?_⟩
    rw [Nat.pow_succ, Nat.mul_succ]
    exact hK' n

/-- **Theorem (Polynomial Advice Length for Sparse Table Encoding)**:
    If `S` is `c`-sparse and `B(n) = n^d + d`, then `encodeTable (sparseTable S (B n))`
    has bit-length bounded by `n^e + e` for a fixed constant `e`. -/
theorem encodeTable_sparseTable_poly_bound {S : Language} {c : Nat}
    (hS : ∀ k, sliceCount S k ≤ k ^ c + c) (d : Nat) :
    ∃ e : Nat, ∀ n : Nat,
      (encodeTable (sparseTable S (n ^ d + d))).length ≤ n ^ e + e := by
  have hB1 : ∀ n, (n ^ d + d) + 1 ≤ (d + 1) * (n ^ d + 1) := by
    intro n; rw [Nat.mul_add, Nat.mul_one]
    have : n ^ d ≤ (d + 1) * n ^ d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rcases poly_pow_bound d c with ⟨Kpow, hKpow⟩
  have hBc : ∀ n, (n ^ d + d) ^ c + c ≤ (Kpow + c) * (n ^ (d * c) + 1) := by
    intro n
    have h1 := hKpow n
    rw [Nat.add_mul]
    have h2 : c ≤ c * (n ^ (d * c) + 1) := Nat.le_mul_of_pos_right c (by omega)
    omega
  have hB2 : ∀ n, 2 * (n ^ d + d) + 2 ≤ (2 * d + 2) * (n ^ d + 1) := by
    intro n
    rw [Nat.mul_add 2, Nat.mul_add (2 * d + 2), Nat.mul_one]
    have : 2 * n ^ d ≤ (2 * d + 2) * n ^ d := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases poly_mul_bound hB1 hBc with ⟨K₁, hK₁⟩
  rcases poly_mul_bound hK₁ hB2 with ⟨K₂, hK₂⟩
  rcases const_mul_pow_le_poly K₂ (d + d * c + d) with ⟨e, he⟩
  refine ⟨e, fun n => ?_⟩
  exact Nat.le_trans (encodeTable_sparseTable_length_le hS (n ^ d + d))
    (Nat.le_trans (hK₂ n) (he n))

/-! ## 5. Full Class-Level Characterization `P/poly = P^SPARSE` -/

/-- A polynomial-time computation model capturing deterministic polynomial-time
    advice verifiers (`P/poly`) and deterministic polynomial-time oracle machines
    (`P^O`), linked by the concrete advice-reconstruction and sparse-table
    simulation reductions verified above. -/
structure ComplexityModel where
  /-- Deterministic polynomial-time two-input verifier `V(x, a)`. -/
  InP2 : (BitString → BitString → Bool) → Prop
  /-- Deterministic polynomial-time oracle machine `M` producing an `OracleTree`
      with polynomially bounded query length. -/
  PolyOracleMachine : Type
  runTree : PolyOracleMachine → BitString → OracleTree
  queryBound : PolyOracleMachine → Nat
  queryBound_spec : ∀ (M : PolyOracleMachine) (x : BitString),
    (runTree M x).maxQueryLen ≤ x.length ^ queryBound M + queryBound M
  /-- Closure 1: Reconstructing `a_{|x|}` from `O` via `reconstructAdvice` and
      running a poly-time verifier `V` is a poly-time oracle machine. -/
  oracleFromAdvice : ∀ (V : BitString → BitString → Bool), InP2 V →
    ∀ (c : Nat), ∃ M : PolyOracleMachine, ∀ (O : Language) (x : BitString),
      (runTree M x).eval O = V x (reconstructAdvice O x.length (x.length ^ c + c))
  /-- Closure 2: Simulating a poly-time oracle machine `M` using a decoded
      advice table `decodeTable adv` is a poly-time two-input verifier. -/
  adviceFromOracle : ∀ (M : PolyOracleMachine),
    InP2 (fun x adv => (runTree M x).eval (tableOracle (decodeTable adv)))

/-- `L ∈ P/poly`: decided by a poly-time verifier with polynomial-length advice. -/
def InPPoly (C : ComplexityModel) (L : Language) : Prop :=
  ∃ (V : BitString → BitString → Bool) (a : Nat → BitString) (c : Nat),
    C.InP2 V ∧
    (∀ n, (a n).length ≤ n ^ c + c) ∧
    (∀ x, L x = V x (a x.length))

/-- `L ∈ P^SPARSE`: decided by a poly-time oracle machine with a sparse oracle `S`. -/
def InPSparse (C : ComplexityModel) (L : Language) : Prop :=
  ∃ (S : Language) (M : C.PolyOracleMachine),
    IsSparse S ∧ ∀ x, L x = (C.runTree M x).eval S

/-- **Main Theorem (`P/poly = P^SPARSE`)**:
    A language has polynomial-size advice if and only if it is polynomial-time
    Turing reducible to a sparse language. -/
theorem p_poly_iff_p_sparse (C : ComplexityModel) (L : Language) :
    InPPoly C L ↔ InPSparse C L := by
  constructor
  · rintro ⟨V, a, c, hV, hlen, hdec⟩
    rcases C.oracleFromAdvice V hV c with ⟨M, hM⟩
    refine ⟨adviceOracle a, M, adviceOracle_isSparse a, fun x => ?_⟩
    rw [hM (adviceOracle a) x, reconstructAdvice_eq a x.length _ (hlen x.length)]
    exact hdec x
  · rintro ⟨S, M, ⟨c, hS⟩, hdec⟩
    let d := C.queryBound M
    let adv : Nat → BitString := fun n => encodeTable (sparseTable S (n ^ d + d))
    rcases encodeTable_sparseTable_poly_bound hS d with ⟨e, he⟩
    refine ⟨fun x a => (C.runTree M x).eval (tableOracle (decodeTable a)),
            adv, e, C.adviceFromOracle M, he, fun x => ?_⟩
    dsimp only [adv]
    rw [decodeTable_encodeTable]
    rw [hdec x]
    exact eval_eq_eval_sparseTable S (x.length ^ d + d) (C.runTree M x) (C.queryBound_spec M x)

#print axioms adviceOracle_isSparse
#print axioms reconstructAdvice_eq
#print axioms sparseTable_length_le
#print axioms eval_eq_eval_sparseTable
#print axioms encodeTable_sparseTable_poly_bound
#print axioms p_poly_iff_p_sparse

end ComplexityTheory.PPolyEqPSparse
