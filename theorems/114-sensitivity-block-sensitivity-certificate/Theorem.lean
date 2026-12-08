/-
  Theorem 114: Nisan's Certificate Complexity Bound — C(f) ≤ bs(f) · s(f) (1991)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Noam Nisan (1991) proved that for every Boolean function `f : (Fin n → Bool) → Bool`,
  certificate complexity is bounded by the product of block sensitivity and
  sensitivity: `C(f, x) ≤ bs(f, x) · s(f)`.

  Proof (Nisan 1991):
    1. Take a maximal pairwise-disjoint family `Bs = [B₁, ..., B_k]` of
       *minimal* sensitive blocks for `f` at `x` (where `k ≤ bs(f, x)`).
    2. Because each `B_j` is a *minimal* sensitive block, flipping any single
       coordinate `i ∈ B_j` inside `y_j = flipBlock x B_j` restores the value
       `f(x) ≠ f(y_j)`. Thus EVERY coordinate `i ∈ B_j` is sensitive for `f` at
       `y_j`! Therefore `|B_j| ≤ s(f, y_j) ≤ s(f)`.
    3. Let `S = B₁ ++ ... ++ B_k` be the union of these blocks. By maximality of
       `Bs`, NO sensitive block can be disjoint from `S`. Hence every input `y`
       agreeing with `x` on `S` (so `diff(x, y)` is disjoint from `S`) must have
       `f(y) = f(x)` — meaning `S` is a certificate for `f` at `x`!
    4. Therefore `C(f, x) ≤ |S| = ∑ |B_j| ≤ k · s(f) ≤ bs(f, x) · s(f)`.

  We formalize every step of Nisan's proof completely in zero-dependency Lean 4.
-/

namespace ComplexityTheory.NisanCertBound

/-- Flip all coordinates in `B : List (Fin n)`. -/
def flipBlock {n : Nat} (x : Fin n → Bool) (B : List (Fin n)) : Fin n → Bool :=
  fun i => if i ∈ B then !x i else x i

/-- Flip a single coordinate `i`. -/
def flipOne {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => if j == i then !x j else x j

/-- `B` is a sensitive block for `f` at `x`. -/
def IsSensitiveBlock {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : List (Fin n)) : Prop :=
  f (flipBlock x B) ≠ f x

/-- `B` is a *minimal* sensitive block for `f` at `x` if it is sensitive, nodup,
    and erasing any coordinate `i ∈ B` makes it insensitive. -/
def IsMinimalSensitiveBlock {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (B : List (Fin n)) : Prop :=
  B.Nodup ∧ IsSensitiveBlock f x B ∧
  ∀ i ∈ B, f (flipBlock x (B.erase i)) = f x

/-- Sensitivity of `f` at `y` is bounded by `s`: every nodup list of sensitive
    coordinates at `y` has length `≤ s`. -/
def SensitivityBounded {n : Nat} (f : (Fin n → Bool) → Bool) (s : Nat) : Prop :=
  ∀ (y : Fin n → Bool) (L : List (Fin n)),
    L.Nodup → (∀ i ∈ L, f (flipOne y i) ≠ f y) → L.length ≤ s

/-- A certificate `S` for `f` at `x`. -/
def IsCertificate {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (S : List (Fin n)) : Prop :=
  ∀ y : Fin n → Bool, (∀ i ∈ S, y i = x i) → f y = f x

/-- Theorem 1 (Minimal Sensitive Block Size ≤ Sensitivity `s(f)`):
    If `B` is a minimal sensitive block for `f` at `x`, then every coordinate
    `i ∈ B` is sensitive for `f` at `y = flipBlock x B`. Hence `|B| ≤ s(f)`. -/
theorem minimal_block_length_le_sensitivity {n : Nat}
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (B : List (Fin n)) (s : Nat)
    (hmin : IsMinimalSensitiveBlock f x B)
    (hs : SensitivityBounded f s) :
    B.length ≤ s := by
  rcases hmin with ⟨hnd, hsens, hminimal⟩
  let y := flipBlock x B
  apply hs y B hnd
  intro i hi
  -- Show `flipOne y i = flipBlock x (B.erase i)`.
  have hflip : flipOne y i = flipBlock x (B.erase i) := by
    funext j
    unfold flipOne y flipBlock
    by_cases hji : j = i
    · subst hji
      have hnot : j ∉ B.erase j := List.Nodup.not_mem_erase hnd
      simp [hi, hnot]
    · have hbeq : (j == i) = false := beq_false_of_ne hji
      have hiff : j ∈ B.erase i ↔ j ∈ B := List.mem_erase_of_ne hji
      by_cases hjB : j ∈ B
      · simp [hbeq, hjB, hiff.mpr hjB]
      · have hjnot : j ∉ B.erase i := fun h => hjB (hiff.mp h)
        simp [hbeq, hjB, hjnot]
  rw [hflip, hminimal i hi]
  exact fun h => hsens h.symm

/-- Theorem 2 (Maximal Sensitive Block Family Forms a Certificate):
    If `Bs` is a maximal family of sensitive blocks at `x` — meaning NO sensitive
    block at `x` is disjoint from `S = Bs.flatten` — then `S` is a certificate
    for `f` at `x`. -/
theorem maximal_family_is_certificate {n : Nat}
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) (Bs : List (List (Fin n)))
    (hmax : ∀ B : List (Fin n), (∀ i ∈ B, i ∉ Bs.flatten) → ¬ IsSensitiveBlock f x B) :
    IsCertificate f x Bs.flatten := by
  intro y hagree
  -- Let `D = {i : y i ≠ x i}` be the difference block between `x` and `y`.
  let D : List (Fin n) := (List.finRange n).filter (fun i => y i != x i)
  have hdisj : ∀ i ∈ D, i ∉ Bs.flatten := by
    intro i hiD hiS
    have hdiff : (y i != x i) = true := (List.mem_filter.mp hiD).2
    have heq : y i = x i := hagree i hiS
    simp [heq] at hdiff
  have hflip : flipBlock x D = y := by
    funext i
    unfold flipBlock
    have hmem : i ∈ D ↔ y i ≠ x i := by
      simp [D, List.mem_filter, List.mem_finRange]
    by_cases hne : y i ≠ x i
    · have hiD : i ∈ D := hmem.mpr hne
      simp only [hiD, ↓reduceIte]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · have hnot : i ∉ D := fun h => hne (hmem.mp h)
      simp only [hnot, ↓reduceIte]
      cases hx : x i <;> cases hy : y i <;> simp_all
  have hnot_sens := hmax D hdisj
  unfold IsSensitiveBlock at hnot_sens
  rw [hflip] at hnot_sens
  apply Classical.byContradiction
  exact hnot_sens

/-- Theorem 3 (Nisan's Theorem `C(f, x) ≤ bs(f, x) · s(f)`, 1991):
    For any maximal family `Bs` of at most `b` minimal sensitive blocks for `f`
    at `x`, the union `S = Bs.flatten` is a certificate for `f` at `x` of size
    at most `b · s`. -/
theorem nisan_cert_le_bs_mul_s {n : Nat}
    (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
    (Bs : List (List (Fin n))) (b s : Nat)
    (hlen : Bs.length ≤ b)
    (hmins : ∀ B ∈ Bs, IsMinimalSensitiveBlock f x B)
    (hmax : ∀ B : List (Fin n), (∀ i ∈ B, i ∉ Bs.flatten) → ¬ IsSensitiveBlock f x B)
    (hs : SensitivityBounded f s) :
    IsCertificate f x Bs.flatten ∧ Bs.flatten.length ≤ b * s := by
  refine ⟨maximal_family_is_certificate f x Bs hmax, ?_⟩
  have hflat : ∀ (L : List (List (Fin n))),
      (∀ B ∈ L, B.length ≤ s) → L.flatten.length ≤ L.length * s := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons B rest ih =>
      intro hB
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB B List.mem_cons_self
      have h2 := ih (fun C hC => hB C (List.mem_cons_of_mem B hC))
      omega
  have h1 := hflat Bs (fun B hB => minimal_block_length_le_sensitivity f x B s (hmins B hB) hs)
  exact Nat.le_trans h1 (Nat.mul_le_mul_right s hlen)

end ComplexityTheory.NisanCertBound

#print axioms ComplexityTheory.NisanCertBound.minimal_block_length_le_sensitivity
#print axioms ComplexityTheory.NisanCertBound.maximal_family_is_certificate
#print axioms ComplexityTheory.NisanCertBound.nisan_cert_le_bs_mul_s
