/-!
# The Sipser–Gács–Lautemann Theorem ($\mathbf{BPP} \subseteq \mathbf{\Sigma_2^p} \cap \mathbf{\Pi_2^p}$)

Zero-dependency Lean 4 formalization of the Sipser–Gács–Lautemann Theorem (1983),
which places bounded-error probabilistic polynomial time inside the second level
of the polynomial hierarchy:

  `BPP ⊆ Σ₂^p ∩ Π₂^p`.

This module proves Lautemann's probabilistic covering argument completely from
first principles over `Vec m := Fin m → Bool` using exact integer counting:

1. **XOR Translation Symmetry (`count_vxor_eq`)**:
   For every `r ∈ {0, 1}^m`, the involution `s ↦ r ⊕ s` preserves cardinality
   of every subset of `{0, 1}^m`.
2. **Product Counting over Shift Tuples (`count_allTuples_pred`)**:
   The number of `k`-tuples `(s₁, ..., s_k) ∈ ({0, 1}^m)^k` all satisfying `Q`
   is identically `|{v : Q v}|^k`.
3. **Lautemann's Covering Lemma (`small_set_no_cover`, `large_set_exists_cover`)**:
   - If `k · |A| < 2^m`, then no `k` XOR-translates of `A` can cover `{0, 1}^m`.
   - If `2^m · |A^c|^k < (2^m)^k`, then some `k` XOR-translates of `A` cover `{0, 1}^m`.
4. **BPP Parameter Instantiation (`lautemann_bpp_characterization`)**:
   For `m ≥ 2` and error probability `≤ 1 / (2m)`, membership in `L` is
   equivalent to the `Σ₂` predicate `∃ (s₁, ..., s_m) ∀ r ∃ j, A(r ⊕ s_j) = true`.
5. **Class Inclusion (`bpp_subset_sigma2_inter_pi2`)**:
   Combining `BPP ⊆ Σ₂^p` with closure of `BPP` under complement yields
   `BPP ⊆ Σ₂^p ∩ Π₂^p`.
-/

namespace ComplexityTheory.SipserGacsLautemann

/-! ## 1. Bitvectors, XOR Group Structure, and Complete Enumeration -/

/-- `m`-bit Boolean vectors `{0, 1}^m`. -/
abbrev Vec (m : Nat) := Fin m → Bool

/-- Bitwise XOR on `{0, 1}^m`. -/
def vxor {m : Nat} (a b : Vec m) : Vec m :=
  fun i => xor (a i) (b i)

private theorem bool_xor_involutive (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem vxor_involutive {m : Nat} (r s : Vec m) :
    vxor r (vxor r s) = s := by
  funext i; exact bool_xor_involutive (r i) (s i)

theorem vxor_right_inj {m : Nat} (r : Vec m) {s₁ s₂ : Vec m}
    (h : vxor r s₁ = vxor r s₂) : s₁ = s₂ := by
  have := congrArg (vxor r) h
  simpa [vxor_involutive] using this

/-- Cons a Boolean head onto an `m`-bit vector. -/
def consVec {m : Nat} (b : Bool) (v : Vec m) : Vec (m + 1) :=
  Fin.cases b v

theorem consVec_inj {m : Nat} {b₁ b₂ : Bool} {v₁ v₂ : Vec m}
    (h : consVec b₁ v₁ = consVec b₂ v₂) : b₁ = b₂ ∧ v₁ = v₂ := by
  constructor
  · exact congrFun h 0
  · funext i; exact congrFun h i.succ

/-- Complete duplicate-free enumeration of all `2^m` vectors in `{0, 1}^m`. -/
def allVecs : (m : Nat) → List (Vec m)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 => (allVecs m).map (consVec false) ++ (allVecs m).map (consVec true)

theorem allVecs_length : ∀ m, (allVecs m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    simp [allVecs, allVecs_length m, Nat.pow_succ, Nat.mul_two]

theorem mem_allVecs : ∀ {m} (v : Vec m), v ∈ allVecs m
  | 0, v => by
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | m + 1, v => by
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

theorem allVecs_nodup : ∀ m, (allVecs m).Nodup
  | 0 => by simp [allVecs]
  | m + 1 => by
    rw [allVecs, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup m),
            nodup_map_inj (fun _ _ h => (consVec_inj h).2) (allVecs_nodup m), ?_⟩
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

/-- Cardinality of a predicate `P` on `{0, 1}^m`. -/
def vecCount {m : Nat} (P : Vec m → Bool) : Nat :=
  ((allVecs m).filter P).length

/-- **XOR Translation Invariance**: shifting by any `r ∈ {0, 1}^m` preserves count. -/
theorem count_vxor_eq {m : Nat} (P : Vec m → Bool) (r : Vec m) :
    vecCount (fun s => P (vxor r s)) = vecCount P := by
  apply Nat.le_antisymm
  · apply nodup_le_length_of_inj _ _ (vxor r) ((allVecs_nodup m).filter _)
    · intro s hs
      rw [List.mem_filter] at hs ⊢
      exact ⟨mem_allVecs _, hs.2⟩
    · intro s₁ _ s₂ _ h; exact vxor_right_inj r h
  · apply nodup_le_length_of_inj _ _ (vxor r) ((allVecs_nodup m).filter _)
    · intro v hv
      rw [List.mem_filter] at hv ⊢
      exact ⟨mem_allVecs _, by simpa [vxor_involutive] using hv.2⟩
    · intro v₁ _ v₂ _ h; exact vxor_right_inj r h

/-! ## 2. Union Bound and Product Counting over Shift Tuples -/

private theorem filter_length_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-- Finite union bound: `|{x ∈ X : ∃ y ∈ Y, R x y}| ≤ ∑_{y ∈ Y} |{x ∈ X : R x y}|`. -/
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

/-- If fewer than `|X|` elements of `X` satisfy `p`, some element of `X` fails `p`. -/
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

/-- Complete enumeration of all `(2^m)^k` shift tuples of length `k` in `({0, 1}^m)^k`. -/
def allTuples (m : Nat) : Nat → List (List (Vec m))
  | 0 => [[]]
  | k + 1 => (allVecs m).flatMap (fun v => (allTuples m k).map (v :: ·))

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

theorem allTuples_length (m : Nat) : ∀ k, (allTuples m k).length = (2 ^ m) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [allTuples, length_flatMap_const (allVecs m) _ ((2 ^ m) ^ k)]
    · rw [allVecs_length, Nat.pow_succ, Nat.mul_comm]
    · intro v _
      simp [allTuples_length m k]

theorem allTuples_mem_length (m : Nat) : ∀ {k ts}, ts ∈ allTuples m k → ts.length = k
  | 0, ts, h => by
    simp only [allTuples, List.mem_singleton] at h; subst h; rfl
  | k + 1, ts, h => by
    simp only [allTuples, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨v, _, ts', hts', rfl⟩
    simp [allTuples_mem_length m hts']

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

private theorem filter_map_eq {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter (fun a => p (f a))).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f a) <;> simp [ih]

/-- **Product Counting Lemma**:
    The number of `k`-tuples in `({0, 1}^m)^k` all of whose entries satisfy `Q`
    equals `(vecCount Q) ^ k`. -/
theorem count_allTuples_pred {m : Nat} (Q : Vec m → Bool) : ∀ k,
    ((allTuples m k).filter (fun ts => ts.all Q)).length = (vecCount Q) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [allTuples, filter_flatMap_length]
    have hinner : ∀ v : Vec m,
        (((allTuples m k).map (v :: ·)).filter (fun ts => ts.all Q)).length =
        if Q v then (vecCount Q) ^ k else 0 := by
      intro v
      rw [filter_map_eq]
      cases hQv : Q v
      · have hnil : (allTuples m k).filter (fun ts => (v :: ts).all Q) = [] := by
          rw [List.filter_eq_nil_iff]
          intro ts _
          simp [List.all_cons, hQv]
        rw [hnil]; rfl
      · have hfun : (fun ts : List (Vec m) => (v :: ts).all Q) = (fun ts => ts.all Q) := by
          funext ts; simp [List.all_cons, hQv]
        rw [hfun]
        simp [count_allTuples_pred Q k]
    have hmap : ((allVecs m).map (fun v =>
        (((allTuples m k).map (v :: ·)).filter (fun ts => ts.all Q)).length)) =
        (allVecs m).map (fun v => if Q v then (vecCount Q) ^ k else 0) := by
      congr 1; funext v; exact hinner v
    rw [hmap, sum_map_ite_const]
    change vecCount Q * vecCount Q ^ k = vecCount Q ^ (k + 1)
    rw [Nat.pow_succ, Nat.mul_comm]

/-! ## 3. Lautemann's Covering Lemma (1983) -/

/-- A list of shifts `shifts` XOR-covers `{0, 1}^m` via `A` if every `r ∈ {0, 1}^m`
    has some `s ∈ shifts` with `A (r ⊕ s) = true`. -/
def Covers {m : Nat} (A : Vec m → Bool) (shifts : List (Vec m)) : Prop :=
  ∀ r : Vec m, ∃ s ∈ shifts, A (vxor r s) = true

/-- **Lautemann's Lemma — Part 1 (Small Set Cannot Cover)**:
    If `k · |A| < 2^m`, then no `k` XOR-translates of `A` can cover `{0, 1}^m`. -/
theorem small_set_no_cover {m k : Nat} (A : Vec m → Bool)
    (hsmall : k * vecCount A < 2 ^ m)
    (shifts : List (Vec m)) (hlen : shifts.length ≤ k) :
    ¬ Covers A shifts := by
  intro hcov
  have hbound :
      ((allVecs m).filter (fun r => shifts.any (fun s => A (vxor r s)))).length ≤
      shifts.length * vecCount A := by
    apply filter_any_length_le (allVecs m) shifts (fun r s => A (vxor r s)) (vecCount A)
    intro s _
    have hcomm : (fun r => A (vxor r s)) = (fun r => A (vxor s r)) := by
      funext r; congr 1; funext i; exact Bool.xor_comm (r i) (s i)
    rw [hcomm]
    exact Nat.le_of_eq (count_vxor_eq A s)
  have hlt : ((allVecs m).filter (fun r => shifts.any (fun s => A (vxor r s)))).length <
      (allVecs m).length := by
    rw [allVecs_length]
    exact Nat.lt_of_le_of_lt (Nat.le_trans hbound (Nat.mul_le_mul_right _ hlen)) hsmall
  rcases exists_false_of_filter_lt _ _ hlt with ⟨r, _, hfalse⟩
  rcases hcov r with ⟨s, hs, htrue⟩
  have hany : shifts.any (fun s => A (vxor r s)) = true :=
    List.any_eq_true.mpr ⟨s, hs, htrue⟩
  rw [hany] at hfalse
  cases hfalse

/-- **Lautemann's Lemma — Part 2 (Large Set Always Has a Cover)**:
    If `2^m · |A^c|^k < (2^m)^k`, then there exist `k` shifts whose XOR-translates
    of `A` cover all of `{0, 1}^m`. -/
theorem large_set_exists_cover {m k : Nat} (A : Vec m → Bool)
    (hlarge : 2 ^ m * (vecCount (fun v => !(A v))) ^ k < (2 ^ m) ^ k) :
    ∃ shifts : List (Vec m), shifts.length = k ∧ Covers A shifts := by
  let bad : List (Vec m) → Vec m → Bool := fun ts r => ts.all (fun s => !(A (vxor r s)))
  have hbound :
      ((allTuples m k).filter (fun ts => (allVecs m).any (fun r => bad ts r))).length ≤
      (allVecs m).length * (vecCount (fun v => !(A v))) ^ k := by
    apply filter_any_length_le (allTuples m k) (allVecs m) bad ((vecCount (fun v => !(A v))) ^ k)
    intro r _
    have hc := count_allTuples_pred (fun s => !(A (vxor r s))) k
    have hshift := count_vxor_eq (fun v => !(A v)) r
    rw [hshift] at hc
    exact Nat.le_of_eq hc
  have hlt : ((allTuples m k).filter (fun ts => (allVecs m).any (fun r => bad ts r))).length <
      (allTuples m k).length := by
    rw [allTuples_length]
    rw [allVecs_length] at hbound
    exact Nat.lt_of_le_of_lt hbound hlarge
  rcases exists_false_of_filter_lt _ _ hlt with ⟨ts, hts_mem, hnotbad⟩
  refine ⟨ts, allTuples_mem_length m hts_mem, fun r => ?_⟩
  have hbad_false : bad ts r = false := by
    apply Classical.byContradiction
    intro hne
    have htrue : bad ts r = true := by cases h : bad ts r <;> simp_all
    have hany : (allVecs m).any (fun r => bad ts r) = true :=
      List.any_eq_true.mpr ⟨r, mem_allVecs r, htrue⟩
    rw [hany] at hnotbad
    cases hnotbad
  -- `ts.all (fun s => !(A (vxor r s))) = false` gives `∃ s ∈ ts, A (vxor r s) = true`
  have hex : ∃ s ∈ ts, (!(A (vxor r s))) = false := by
    apply Classical.byContradiction
    intro hno
    have hall : ts.all (fun s => !(A (vxor r s))) = true := by
      rw [List.all_eq_true]
      intro s hs
      cases h : !(A (vxor r s))
      · exact absurd ⟨s, hs, h⟩ hno
      · rfl
    dsimp only [bad] at hbad_false
    rw [hall] at hbad_false
    cases hbad_false
  rcases hex with ⟨s, hs, hnot⟩
  exact ⟨s, hs, by simpa using hnot⟩

/-! ## 4. Concrete BPP Parameter Instantiation (`error ≤ 1 / (2m)`) -/

private theorem two_pow_lt_four_pow {m : Nat} (hm : m ≥ 1) :
    2 ^ m < 4 ^ m := by
  have h4 : 4 ^ m = 2 ^ m * 2 ^ m := by
    rw [← Nat.mul_pow]
  rw [h4]
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hge2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  calc 2 ^ m = 2 ^ m * 1 := (Nat.mul_one _).symm
    _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- **Lautemann's BPP Characterization**:
    For `m ≥ 2` and any randomized acceptance set `A : {0, 1}^m → Bool` with
    amplified error `≤ 1 / (2m)`:
    - If `A` accepts with probability `≥ 1 - 1 / (2m)`, then `m` shifts cover `{0, 1}^m`.
    - If `A` accepts with probability `≤ 1 / (2m)`, then no `m` shifts cover `{0, 1}^m`. -/
theorem lautemann_bpp_characterization {m : Nat} (hm : m ≥ 2) (A : Vec m → Bool) :
    (vecCount (fun v => !(A v)) * (2 * m) ≤ 2 ^ m →
      ∃ shifts : List (Vec m), shifts.length = m ∧ Covers A shifts) ∧
    (vecCount A * (2 * m) ≤ 2 ^ m →
      ∀ shifts : List (Vec m), shifts.length = m → ¬ Covers A shifts) := by
  constructor
  · intro herr
    apply large_set_exists_cover
    have h4le : 4 * vecCount (fun v => !(A v)) ≤ 2 ^ m := by
      have : 4 ≤ 2 * m := by omega
      calc 4 * vecCount (fun v => !(A v))
          = vecCount (fun v => !(A v)) * 4 := Nat.mul_comm _ _
        _ ≤ vecCount (fun v => !(A v)) * (2 * m) := Nat.mul_le_mul_left _ this
        _ ≤ 2 ^ m := herr
    have hpow : 4 ^ m * (vecCount (fun v => !(A v))) ^ m ≤ (2 ^ m) ^ m := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left h4le m
    by_cases hz : vecCount (fun v => !(A v)) = 0
    · rw [hz, Nat.zero_pow (by omega : m > 0), Nat.mul_zero]
      exact Nat.pow_pos (Nat.two_pow_pos m)
    · have hcpos : 0 < (vecCount (fun v => !(A v))) ^ m :=
        Nat.pow_pos (Nat.pos_of_ne_zero hz)
      have hlt : 2 ^ m * (vecCount (fun v => !(A v))) ^ m <
          4 ^ m * (vecCount (fun v => !(A v))) ^ m :=
        Nat.mul_lt_mul_of_pos_right (two_pow_lt_four_pow (by omega)) hcpos
      exact Nat.lt_of_lt_of_le hlt hpow
  · intro herr shifts hlen
    apply small_set_no_cover A _ shifts (Nat.le_of_eq hlen)
    by_cases hz : vecCount A = 0
    · rw [hz, Nat.mul_zero]; exact Nat.two_pow_pos m
    · have hpos : 0 < vecCount A := Nat.pos_of_ne_zero hz
      have hlt : m * vecCount A < (2 * m) * vecCount A :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos
      rw [Nat.mul_comm (2 * m)] at hlt
      exact Nat.lt_of_lt_of_le hlt herr

/-! ## 5. Complexity-Class Inclusion: `BPP ⊆ Σ₂^p ∩ Π₂^p` -/

abbrev BitString := List Bool
abbrev Language := BitString → Bool

/-- Minimal complexity interface capturing amplified `BPP`, `Σ₂^p`, and `Π₂^p`
    via polynomial-time verifiers over fixed-length random/witness strings. -/
structure PolyVerifierModel where
  /-- A language `L` is in `BPP` (in standard error-amplified form: error `≤ 1 / (2 m(n))`
      with `m(n) ≥ 2` polynomially bounded). -/
  InPolyRand : (m : Nat → Nat) → ((x : BitString) → Vec (m x.length) → Bool) → Prop
  /-- A language `L` is in `Σ₂^p` if `L x = true ↔ ∃ y ∈ Y_n, ∀ z ∈ Z_n, R x y z = true`
      for a polynomial-time predicate `R` on polynomially bounded witnesses. -/
  InSigma2 : Language → Prop
  /-- Closure: if `V(x, r)` is poly-time, then the `Σ₂` covering predicate
      `∃ (s₁, ..., s_m) ∀ r ∃ j, V(x, r ⊕ s_j)` is in `Σ₂^p`. -/
  sigma2_of_cover : ∀ (m : Nat → Nat) (V : (x : BitString) → Vec (m x.length) → Bool),
    InPolyRand m V →
    ∀ (L : Language),
      (∀ x, L x = true ↔ ∃ shifts : List (Vec (m x.length)),
        shifts.length = m x.length ∧ Covers (V x) shifts) →
      InSigma2 L
  /-- Closure of poly-time randomized verifiers under output negation. -/
  polyRand_compl : ∀ (m : Nat → Nat) (V : (x : BitString) → Vec (m x.length) → Bool),
    InPolyRand m V → InPolyRand m (fun x r => !(V x r))

/-- `L ∈ BPP` (amplified form with error `≤ 1 / (2 m(|x|))`, `m(|x|) ≥ 2`). -/
def InBPP (M : PolyVerifierModel) (L : Language) : Prop :=
  ∃ (m : Nat → Nat) (V : (x : BitString) → Vec (m x.length) → Bool),
    M.InPolyRand m V ∧
    (∀ n, m n ≥ 2) ∧
    (∀ x, L x = true → vecCount (fun r => !(V x r)) * (2 * m x.length) ≤ 2 ^ (m x.length)) ∧
    (∀ x, L x = false → vecCount (V x) * (2 * m x.length) ≤ 2 ^ (m x.length))

/-- `L ∈ Π₂^p` iff `compl L ∈ Σ₂^p`. -/
def InPi2 (M : PolyVerifierModel) (L : Language) : Prop :=
  M.InSigma2 (fun x => !(L x))

/-- **`BPP ⊆ Σ₂^p` (Sipser–Gács–Lautemann, 1983)**. -/
theorem bpp_subset_sigma2 (M : PolyVerifierModel) (L : Language)
    (hL : InBPP M L) : M.InSigma2 L := by
  rcases hL with ⟨m, V, hV, hm, hacc, hrej⟩
  apply M.sigma2_of_cover m V hV L
  intro x
  have hchar := lautemann_bpp_characterization (hm x.length) (V x)
  constructor
  · intro htrue
    exact hchar.1 (hacc x htrue)
  · rintro ⟨shifts, hlen, hcov⟩
    cases hLx : L x
    · exact absurd hcov (hchar.2 (hrej x hLx) shifts hlen)
    · rfl

/-- `BPP` is closed under complement. -/
theorem bpp_closed_under_compl (M : PolyVerifierModel) (L : Language)
    (hL : InBPP M L) : InBPP M (fun x => !(L x)) := by
  rcases hL with ⟨m, V, hV, hm, hacc, hrej⟩
  refine ⟨m, fun x r => !(V x r), M.polyRand_compl m V hV, hm, ?_, ?_⟩
  · intro x htrue
    have hLx : L x = false := by simpa using htrue
    have hfun : (fun r => !!(V x r)) = V x := by funext r; simp
    rw [hfun]
    exact hrej x hLx
  · intro x hfalse
    have hLx : L x = true := by simpa using hfalse
    exact hacc x hLx

/-- **Main Theorem (Sipser–Gács–Lautemann, 1983)**:
    `BPP ⊆ Σ₂^p ∩ Π₂^p`. -/
theorem bpp_subset_sigma2_inter_pi2 (M : PolyVerifierModel) (L : Language)
    (hL : InBPP M L) : M.InSigma2 L ∧ InPi2 M L :=
  ⟨bpp_subset_sigma2 M L hL,
   bpp_subset_sigma2 M (fun x => !(L x)) (bpp_closed_under_compl M L hL)⟩

#print axioms count_vxor_eq
#print axioms count_allTuples_pred
#print axioms small_set_no_cover
#print axioms large_set_exists_cover
#print axioms lautemann_bpp_characterization
#print axioms bpp_subset_sigma2_inter_pi2

end ComplexityTheory.SipserGacsLautemann
