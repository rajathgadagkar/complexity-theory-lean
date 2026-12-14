/-!
# Theorem 179: Fine-Grained 3-SUM Reductions (3-SUM ↔ 3-Array 3-SUM ↔ Target-Sum)

## Formalized Results
1. `threeSum3_iff_targetSum`: Exact reduction between 3-Array 3-SUM (zero target) and arbitrary Target-Sum `t`.
2. `threeSum_to_threeSum3`: Exact embedding of single-array 3-SUM into 3-Array 3-SUM.
3. `threeSum3_iff_threeSum`: Exact residue-tagged reduction (`10a+1, 10b+2, 10c-3`) from
   3-Array 3-SUM to single-array 3-SUM preserving exact `O(n)` array size.
4. `conv3Sum_implies_threeSum3`: Fine-grained index-packing reduction from Convolution-3SUM
   (`A[i] + B[j] = C[i + j]`) to 3-Array 3-SUM.
-/

namespace ComplexityTheory.FineGrained3SUM

/-- Single-array 3-SUM: there exist indices `i, j, k` with `A i + A j + A k = 0`. -/
def Has3Sum {n : Nat} (A : Fin n → Int) : Prop :=
  ∃ i j k : Fin n, A i + A j + A k = 0

/-- 3-Array 3-SUM: there exist `i, j, k` with `A i + B j + C k = 0`. -/
def Has3Sum3 {n : Nat} (A B C : Fin n → Int) : Prop :=
  ∃ i j k : Fin n, A i + B j + C k = 0

/-- Target-Sum: there exist `i, j, k` with `A i + B j + C k = t`. -/
def HasTargetSum {n : Nat} (A B C : Fin n → Int) (t : Int) : Prop :=
  ∃ i j k : Fin n, A i + B j + C k = t

/-- **Theorem 179a (3-Array 3-SUM ↔ Target-Sum)**: Shifting `C` by `-t` reduces Target-Sum
    equivalently to zero-target 3-Array 3-SUM. -/
theorem threeSum3_iff_targetSum {n : Nat} (A B C : Fin n → Int) (t : Int) :
    HasTargetSum A B C t ↔ Has3Sum3 A B (fun k => C k - t) := by
  constructor
  · rintro ⟨i, j, k, h⟩
    exact ⟨i, j, k, by dsimp only; omega⟩
  · rintro ⟨i, j, k, h⟩
    exact ⟨i, j, k, by dsimp only at h; omega⟩

/-- **Theorem 179b (3-SUM → 3-Array 3-SUM)**: Single-array 3-SUM is the diagonal case `A = B = C`. -/
theorem threeSum_to_threeSum3 {n : Nat} (A : Fin n → Int) :
    Has3Sum A ↔ Has3Sum3 A A A := Iff.rfl

/-- Encode three length-`n` arrays `A, B, C` into a single array of length `3 * n`
    using modulo-10 residue tags `{1, 2, -3}` whose unique zero-sum triple mod 10 is `{1, 2, -3}`. -/
def encode3To1 {n : Nat} (A B C : Fin n → Int) (idx : Fin (3 * n)) : Int :=
  if h1 : idx.val < n then
    10 * A ⟨idx.val, h1⟩ + 1
  else if h2 : idx.val < 2 * n then
    10 * B ⟨idx.val - n, by omega⟩ + 2
  else
    10 * C ⟨idx.val - 2 * n, by omega⟩ - 3

/-- Helper: among `{1, 2, -3}`, the only way `r₁ + r₂ + r₃ ≡ 0 (mod 10)` is when `{r₁, r₂, r₃}`
    is a permutation of `{1, 2, -3}`. -/
private theorem mod10_unique_triple (a b c : Int) (r₁ r₂ r₃ : Int)
    (h1 : r₁ = 1 ∨ r₁ = 2 ∨ r₁ = -3)
    (h2 : r₂ = 1 ∨ r₂ = 2 ∨ r₂ = -3)
    (h3 : r₃ = 1 ∨ r₃ = 2 ∨ r₃ = -3)
    (hsum : (10 * a + r₁) + (10 * b + r₂) + (10 * c + r₃) = 0) :
    (r₁ = 1 ∧ r₂ = 2 ∧ r₃ = -3) ∨
    (r₁ = 1 ∧ r₂ = -3 ∧ r₃ = 2) ∨
    (r₁ = 2 ∧ r₂ = 1 ∧ r₃ = -3) ∨
    (r₁ = 2 ∧ r₂ = -3 ∧ r₃ = 1) ∨
    (r₁ = -3 ∧ r₂ = 1 ∧ r₃ = 2) ∨
    (r₁ = -3 ∧ r₂ = 2 ∧ r₃ = 1) := by
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl <;>
  rcases h3 with rfl | rfl | rfl <;>
  omega

/-- **Theorem 179c (3-Array 3-SUM ↔ Single-Array 3-SUM)**:
    `Has3Sum3 A B C ↔ Has3Sum (encode3To1 A B C)`. -/
theorem threeSum3_iff_threeSum {n : Nat} (A B C : Fin n → Int) :
    Has3Sum3 A B C ↔ Has3Sum (encode3To1 A B C) := by
  constructor
  · rintro ⟨i, j, k, h⟩
    refine ⟨⟨i.val, by omega⟩, ⟨n + j.val, by omega⟩, ⟨2 * n + k.val, by omega⟩, ?_⟩
    have h1 : encode3To1 A B C ⟨i.val, by omega⟩ = 10 * A i + 1 := by
      simp [encode3To1, i.isLt]
    have h2 : encode3To1 A B C ⟨n + j.val, by omega⟩ = 10 * B j + 2 := by
      have hlt1 : ¬ (n + j.val < n) := by omega
      have hlt2 : n + j.val < 2 * n := by omega
      simp [encode3To1, hlt1, hlt2]
    have h3 : encode3To1 A B C ⟨2 * n + k.val, by omega⟩ = 10 * C k - 3 := by
      have hlt1 : ¬ (2 * n + k.val < n) := by omega
      have hlt2 : ¬ (2 * n + k.val < 2 * n) := by omega
      simp [encode3To1, hlt1, hlt2]
    rw [h1, h2, h3]
    omega
  · rintro ⟨p, q, r, hsum⟩
    -- Case-split on which block (`A`, `B`, or `C`) each of `p, q, r` lies in.
    by_cases hp1 : p.val < n <;> by_cases hp2 : p.val < 2 * n <;>
    by_cases hq1 : q.val < n <;> by_cases hq2 : q.val < 2 * n <;>
    by_cases hr1 : r.val < n <;> by_cases hr2 : r.val < 2 * n
    all_goals
      try (simp only [encode3To1, hp1, hp2, hq1, hq2, hr1, hr2, dite_true, dite_false] at hsum)
      try omega
    · exact ⟨⟨p.val, hp1⟩, ⟨q.val - n, by omega⟩, ⟨r.val - 2 * n, by omega⟩, by omega⟩
    · exact ⟨⟨p.val, hp1⟩, ⟨r.val - n, by omega⟩, ⟨q.val - 2 * n, by omega⟩, by omega⟩
    · exact ⟨⟨q.val, hq1⟩, ⟨p.val - n, by omega⟩, ⟨r.val - 2 * n, by omega⟩, by omega⟩
    · exact ⟨⟨r.val, hr1⟩, ⟨p.val - n, by omega⟩, ⟨q.val - 2 * n, by omega⟩, by omega⟩
    · exact ⟨⟨q.val, hq1⟩, ⟨r.val - n, by omega⟩, ⟨p.val - 2 * n, by omega⟩, by omega⟩
    · exact ⟨⟨r.val, hr1⟩, ⟨q.val - n, by omega⟩, ⟨p.val - 2 * n, by omega⟩, by omega⟩

/-- Convolution-3SUM: there exist `i, j` with `i + j < n` and `A i + B j = C (i + j)`. -/
def HasConv3Sum {n : Nat} (A B C : Fin n → Int) : Prop :=
  ∃ (i j : Fin n) (hij : i.val + j.val < n), A i + B j = C ⟨i.val + j.val, hij⟩

/-- **Theorem 179d (Convolution-3SUM ↔ Index-Packed 3-Array 3-SUM)**:
    Packing the index into the low `2n`-radix digit reduces `HasConv3Sum` to `Has3Sum3`
    whenever `2 * n` exceeds all index sums (`i + j - k ∈ (-n, 2n)`). -/
theorem conv3Sum_iff_packed_threeSum3 {n : Nat} (hn : n ≥ 1) (A B C : Fin n → Int) :
    HasConv3Sum A B C ↔
      Has3Sum3 (fun i => (3 * n : Int) * A i + i.val)
               (fun j => (3 * n : Int) * B j + j.val)
               (fun k => -(3 * n : Int) * C k - k.val) := by
  constructor
  · rintro ⟨i, j, hij, heq⟩
    refine ⟨i, j, ⟨i.val + j.val, hij⟩, ?_⟩
    simp only []
    have hval : ((⟨i.val + j.val, hij⟩ : Fin n).val : Int) = (i.val : Int) + (j.val : Int) := by
      simp
    rw [hval]
    have hmul : (3 * n : Int) * A i + (3 * n : Int) * B j - (3 * n : Int) * C ⟨i.val + j.val, hij⟩ = 0 := by
      have : A i + B j - C ⟨i.val + j.val, hij⟩ = 0 := by omega
      calc (3 * n : Int) * A i + (3 * n : Int) * B j - (3 * n : Int) * C ⟨i.val + j.val, hij⟩
          = (3 * n : Int) * (A i + B j - C ⟨i.val + j.val, hij⟩) := by
              rw [Int.mul_sub, Int.mul_add]
        _ = (3 * n : Int) * 0 := by rw [this]
        _ = 0 := Int.mul_zero _
    have hneg : -(3 * (n : Int)) * C ⟨i.val + j.val, hij⟩ = -((3 * (n : Int)) * C ⟨i.val + j.val, hij⟩) :=
      Int.neg_mul _ _
    rw [hneg]
    omega
  · rintro ⟨i, j, k, hsum⟩
    dsimp only at hsum
    have hdiv : (3 * n : Int) * (A i + B j - C k) + ((i.val : Int) + (j.val : Int) - (k.val : Int)) = 0 := by
      have hm : (3 * n : Int) * (A i + B j - C k) =
          (3 * n : Int) * A i + (3 * n : Int) * B j - (3 * n : Int) * C k := by
        rw [Int.mul_sub, Int.mul_add]
      have hneg : -(3 * (n : Int)) * C k = -((3 * (n : Int)) * C k) := Int.neg_mul _ _
      rw [hneg] at hsum
      omega
    have hbound1 : -((3 * n : Int)) < (i.val : Int) + (j.val : Int) - (k.val : Int) := by
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; omega
    have hbound2 : (i.val : Int) + (j.val : Int) - (k.val : Int) < (3 * n : Int) := by
      have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; omega
    have hq_zero : A i + B j - C k = 0 := by
      rcases Int.lt_trichotomy (A i + B j - C k) 0 with hlt | heq | hgt
      · exfalso
        have hle : A i + B j - C k ≤ -1 := by omega
        have hmul : (3 * n : Int) * (A i + B j - C k) ≤ (3 * n : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have hmul1 : (3 * n : Int) * (-1) = -(3 * n : Int) := by omega
        omega
      · exact heq
      · exfalso
        have hge : 1 ≤ A i + B j - C k := by omega
        have hmul : (3 * n : Int) * 1 ≤ (3 * n : Int) * (A i + B j - C k) :=
          Int.mul_le_mul_of_nonneg_left hge (by omega)
        have hmul1 : (3 * n : Int) * 1 = (3 * n : Int) := Int.mul_one _
        omega
    have hk_eq : i.val + j.val = k.val := by
      rw [hq_zero, Int.mul_zero, Int.zero_add] at hdiv
      omega
    have hij : i.val + j.val < n := by rw [hk_eq]; exact k.isLt
    refine ⟨i, j, hij, ?_⟩
    have hfin : (⟨i.val + j.val, hij⟩ : Fin n) = k := Fin.ext hk_eq
    rw [hfin]
    omega

#print axioms threeSum3_iff_targetSum
#print axioms threeSum_to_threeSum3
#print axioms threeSum3_iff_threeSum
#print axioms conv3Sum_iff_packed_threeSum3

end ComplexityTheory.FineGrained3SUM
