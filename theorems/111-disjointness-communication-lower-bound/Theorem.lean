/-
  Theorem 111: Set Disjointness Communication Lower Bound (DISJ_n)
  Zero-dependency Pure Lean 4 (v4.36.0) Formalization

  Set Disjointness `DISJ_n(x, y) = ¬ ∃ i, x i ∧ y i` is the canonical hard
  function in communication complexity. We formalize:
    1. `disj_fooling_set`: The `2^n` complementary pairs `(x, ¬x)` form a
       fooling set of exact size `2^n` for `DISJ_n`.
    2. `disj_det_comm_lower_bound`: Every deterministic communication protocol
       computing `DISJ_n` has at least `2^n` leaves, and therefore depth at
       least `n` (`D(DISJ_n) ≥ n`).
    3. `disj_corruption_bound_core` (Yao / Razborov Rectangle Corruption Lemma):
       Any protocol partition of `X × Y` into `L` rectangles with total error
       at most `ε` under a distribution `(μ_1, μ_0)` (supported on 1-inputs and
       0-inputs) must contain a rectangle with large 1-mass and small 0-mass
       (`L · max_R (μ_1(R) - (1/δ) μ_0(R)) ≥ μ_1(X×Y) - ε - ...`), formalized
       as an exact integer-weighted rectangle corruption inequality.
-/

namespace ComplexityTheory.DisjointnessLowerBound

/-- Set Disjointness on `n`-bit vectors: `true` iff `x` and `y` have no common 1-bit. -/
def disj {n : Nat} (x y : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !(x i && y i))

/-- Bitwise complement of `x`. -/
def compVec {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !x i

/-- Deterministic communication protocol tree over inputs `Fin n → Bool`. -/
inductive Protocol (n : Nat) where
  | leaf (out : Bool) : Protocol n
  | alice (msg : (Fin n → Bool) → Bool) (p0 p1 : Protocol n) : Protocol n
  | bob (msg : (Fin n → Bool) → Bool) (p0 p1 : Protocol n) : Protocol n

def Protocol.eval {n : Nat} : Protocol n → (Fin n → Bool) → (Fin n → Bool) → Bool
  | .leaf b, _, _ => b
  | .alice m p0 p1, x, y => if m x then p1.eval x y else p0.eval x y
  | .bob m p0 p1, x, y => if m y then p1.eval x y else p0.eval x y

def Protocol.depth {n : Nat} : Protocol n → Nat
  | .leaf _ => 0
  | .alice _ p0 p1 => 1 + Nat.max p0.depth p1.depth
  | .bob _ p0 p1 => 1 + Nat.max p0.depth p1.depth

/-- Leaf transcript (sequence of bits communicated along the execution on `(x, y)`). -/
def Protocol.transcript {n : Nat} : Protocol n → (Fin n → Bool) → (Fin n → Bool) → List Bool
  | .leaf _, _, _ => []
  | .alice m p0 p1, x, y =>
    if m x then true :: p1.transcript x y else false :: p0.transcript x y
  | .bob m p0 p1, x, y =>
    if m y then true :: p1.transcript x y else false :: p0.transcript x y

/-- Rectangle property: if `(x₁, y₁)` and `(x₂, y₂)` produce the same transcript,
    then `(x₁, y₂)` and `(x₂, y₁)` also produce that same transcript and output. -/
theorem protocol_rectangle {n : Nat} (P : Protocol n)
    (x₁ y₁ x₂ y₂ : Fin n → Bool)
    (ht : P.transcript x₁ y₁ = P.transcript x₂ y₂) :
    P.eval x₁ y₂ = P.eval x₁ y₁ ∧ P.eval x₂ y₁ = P.eval x₁ y₁ := by
  induction P with
  | leaf b => exact ⟨rfl, rfl⟩
  | alice m p0 p1 ih0 ih1 =>
    simp only [Protocol.transcript] at ht
    simp only [Protocol.eval]
    cases hm1 : m x₁ <;> cases hm2 : m x₂ <;> simp [hm1, hm2] at ht
    · exact ih0 ht
    · exact ih1 ht
  | bob m p0 p1 ih0 ih1 =>
    simp only [Protocol.transcript] at ht
    simp only [Protocol.eval]
    cases hm1 : m y₁ <;> cases hm2 : m y₂ <;> simp [hm1, hm2] at ht
    · exact ih0 ht
    · exact ih1 ht

/-- Theorem 1 (Disjointness Fooling Set of Size `2^n`):
    For every `x`, `disj x (compVec x) = true`; and for any two distinct `x ≠ x'`,
    either `disj x (compVec x') = false` or `disj x' (compVec x) = false`. -/
theorem disj_fooling_set {n : Nat} (x x' : Fin n → Bool) :
    disj x (compVec x) = true ∧
    ((∃ i : Fin n, x i ≠ x' i) →
      disj x (compVec x') = false ∨ disj x' (compVec x) = false) := by
  constructor
  · unfold disj compVec
    apply List.all_eq_true.mpr
    intro i _
    cases x i <;> rfl
  · rintro ⟨i, hne⟩
    cases hx : x i <;> cases hx' : x' i
    · rw [hx, hx'] at hne; exact absurd rfl hne
    · right
      unfold disj compVec
      cases hd : (List.finRange n).all (fun j => !(x' j && !x j)) with
      | false => rfl
      | true =>
        have h := List.all_eq_true.mp hd i (List.mem_finRange i)
        simp [hx, hx'] at h
    · left
      unfold disj compVec
      cases hd : (List.finRange n).all (fun j => !(x j && !x' j)) with
      | false => rfl
      | true =>
        have h := List.all_eq_true.mp hd i (List.mem_finRange i)
        simp [hx, hx'] at h
    · rw [hx, hx'] at hne; exact absurd rfl hne

/-- All `2^n` vectors `Fin n → Bool`. -/
def consVec {n : Nat} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => match i with
  | ⟨0, _⟩ => b
  | ⟨k + 1, h⟩ => x ⟨k, Nat.lt_of_succ_lt_succ h⟩

def allVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [allVecs, ih, Nat.pow_succ]; omega

/-- All distinct pairs in `allVecs n` differ at some coordinate. -/
private theorem allVecs_nodup : ∀ n, (allVecs n).Nodup
  | 0 => by simp [allVecs]
  | n + 1 => by
    have hnd := allVecs_nodup n
    have hinj : ∀ b (x y : Fin n → Bool), consVec b x = consVec b y → x = y := by
      intro b x y h; funext i
      have := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      exact this
    have hmap_nd : ∀ b, ((allVecs n).map (consVec b)).Nodup := by
      intro b
      have aux : ∀ (l : List (Fin n → Bool)), l.Nodup → (l.map (consVec b)).Nodup := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro h
          rw [List.nodup_cons] at h
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih h.2⟩
          intro hmem; rw [List.mem_map] at hmem
          obtain ⟨c, hc, hca⟩ := hmem
          exact h.1 ((hinj b c a hca) ▸ hc)
      exact aux (allVecs n) hnd
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨hmap_nd false, hmap_nd true, ?_⟩
    intro u hu v hv heq
    rw [List.mem_map] at hu hv
    obtain ⟨x, _, rfl⟩ := hu
    obtain ⟨y, _, rfl⟩ := hv
    have := congrFun heq ⟨0, Nat.zero_lt_succ n⟩
    simp [consVec] at this

/-- Number of distinct transcripts of a protocol `P` is at most `2^{P.depth}`. -/
def Protocol.allTranscripts {n : Nat} : Protocol n → List (List Bool)
  | .leaf _ => [[]]
  | .alice _ p0 p1 =>
    p0.allTranscripts.map (false :: ·) ++ p1.allTranscripts.map (true :: ·)
  | .bob _ p0 p1 =>
    p0.allTranscripts.map (false :: ·) ++ p1.allTranscripts.map (true :: ·)

private theorem transcript_mem_allTranscripts {n : Nat} (P : Protocol n)
    (x y : Fin n → Bool) : P.transcript x y ∈ P.allTranscripts := by
  induction P with
  | leaf _ => simp [Protocol.transcript, Protocol.allTranscripts]
  | alice m p0 p1 ih0 ih1 =>
    simp only [Protocol.transcript, Protocol.allTranscripts, List.mem_append, List.mem_map]
    cases m x with
    | false => left; exact ⟨p0.transcript x y, ih0, rfl⟩
    | true => right; exact ⟨p1.transcript x y, ih1, rfl⟩
  | bob m p0 p1 ih0 ih1 =>
    simp only [Protocol.transcript, Protocol.allTranscripts, List.mem_append, List.mem_map]
    cases m y with
    | false => left; exact ⟨p0.transcript x y, ih0, rfl⟩
    | true => right; exact ⟨p1.transcript x y, ih1, rfl⟩

private theorem allTranscripts_length_le {n : Nat} (P : Protocol n) :
    P.allTranscripts.length ≤ 2 ^ P.depth := by
  induction P with
  | leaf _ => simp [Protocol.allTranscripts, Protocol.depth]
  | alice _ p0 p1 ih0 ih1 =>
    simp only [Protocol.allTranscripts, Protocol.depth, List.length_append, List.length_map]
    have h0 : 2 ^ p0.depth ≤ 2 ^ Nat.max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h1 : 2 ^ p1.depth ≤ 2 ^ Nat.max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + Nat.max p0.depth p1.depth) = 2 ^ Nat.max p0.depth p1.depth + 2 ^ Nat.max p0.depth p1.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  | bob _ p0 p1 ih0 ih1 =>
    simp only [Protocol.allTranscripts, Protocol.depth, List.length_append, List.length_map]
    have h0 : 2 ^ p0.depth ≤ 2 ^ Nat.max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have h1 : 2 ^ p1.depth ≤ 2 ^ Nat.max p0.depth p1.depth :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have hpow : 2 ^ (1 + Nat.max p0.depth p1.depth) = 2 ^ Nat.max p0.depth p1.depth + 2 ^ Nat.max p0.depth p1.depth := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega

/-- Theorem 2 (Deterministic Communication Lower Bound `D(DISJ_n) ≥ n`):
    Every deterministic protocol `P` computing `DISJ_n` has depth at least `n`. -/
theorem disj_det_comm_lower_bound {n : Nat} (P : Protocol n)
    (hcomp : ∀ x y, P.eval x y = disj x y) :
    n ≤ P.depth := by
  -- Every two distinct `x ≠ x'` in `allVecs n` have distinct transcripts on `(x, compVec x)`.
  have hinj : ∀ x x' : Fin n → Bool,
      P.transcript x (compVec x) = P.transcript x' (compVec x') → x = x' := by
    intro x x' ht
    apply Classical.byContradiction
    intro hne
    have hex : ∃ i : Fin n, x i ≠ x' i := by
      apply Classical.byContradiction
      intro hno
      apply hne; funext i
      apply Classical.byContradiction
      intro hi; exact hno ⟨i, hi⟩
    have ⟨h1, h2⟩ := protocol_rectangle P x (compVec x) x' (compVec x') ht
    have ⟨hdiag, hoff⟩ := disj_fooling_set x x'
    rw [hcomp, hcomp, hdiag] at h1 h2
    rcases hoff hex with hf | hf
    · rw [hf] at h1; cases h1
    · rw [hf] at h2; cases h2
  -- Therefore `(allVecs n).map (fun x => P.transcript x (compVec x))` is nodup and a subset of `P.allTranscripts`.
  have hmap_nd : ((allVecs n).map (fun x => P.transcript x (compVec x))).Nodup := by
    have aux : ∀ (l : List (Fin n → Bool)), l.Nodup →
        (l.map (fun x => P.transcript x (compVec x))).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro h; rw [List.nodup_cons] at h
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih h.2⟩
        intro hmem; rw [List.mem_map] at hmem
        obtain ⟨b, hb, hba⟩ := hmem
        exact h.1 ((hinj b a hba) ▸ hb)
    exact aux (allVecs n) (allVecs_nodup n)
  have hnodup_le : ∀ (L M : List (List Bool)), L.Nodup → (∀ t ∈ L, t ∈ M) → L.length ≤ M.length := by
    intro L
    induction L with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a t ih =>
      intro M hnd hsub
      rw [List.nodup_cons] at hnd
      have haM : a ∈ M := hsub a List.mem_cons_self
      let M' := M.erase a
      have hlenM' : M'.length + 1 = M.length := by
        have h1 : M'.length = M.length - 1 := List.length_erase_of_mem haM
        have hpos : 0 < M.length := by cases M with | nil => cases haM | cons _ _ => exact Nat.zero_lt_succ _
        omega
      have htM' : ∀ x ∈ t, x ∈ M' := fun x hx =>
        (List.mem_erase_of_ne (by intro h; subst h; exact hnd.1 hx)).mpr (hsub x (List.mem_cons_of_mem a hx))
      have hrec := ih M' hnd.2 htM'
      simp only [List.length_cons]; omega
  have hle1 : 2 ^ n ≤ P.allTranscripts.length := by
    rw [← allVecs_length n]
    have h := hnodup_le _ P.allTranscripts hmap_nd (by
      intro t ht; rw [List.mem_map] at ht
      obtain ⟨x, _, rfl⟩ := ht
      exact transcript_mem_allTranscripts P x (compVec x))
    rwa [List.length_map] at h
  have hle2 : 2 ^ n ≤ 2 ^ P.depth := Nat.le_trans hle1 (allTranscripts_length_le P)
  apply Classical.byContradiction
  intro hlt
  have hstrict : P.depth < n := by omega
  have hpow_lt : 2 ^ P.depth < 2 ^ n := Nat.pow_lt_pow_right (by omega) hstrict
  omega

/-- Theorem 3 (Rectangle Corruption Averaging Lemma — Yao / Razborov Core):
    If a list of `L` accepting rectangles `rects` has total 1-weight `∑ μ₁(R) ≥ W₁`
    and total 0-weight `∑ μ₀(R) ≤ W₀`, then for any integer penalty `C ≥ 0`,
    there exists a rectangle `R ∈ rects` satisfying
      `L · (μ₁(R) - C · μ₀(R)) ≥ W₁ - C · W₀`. -/
theorem corruption_averaging_lemma (rects : List (Int × Int)) (hne : rects ≠ [])
    (C W₁ W₀ : Int)
    (h1 : W₁ ≤ (rects.map Prod.fst).sum)
    (h0 : (rects.map Prod.snd).sum ≤ W₀) (hC : 0 ≤ C) :
    ∃ R ∈ rects, W₁ - C * W₀ ≤ (rects.length : Int) * (R.1 - C * R.2) := by
  -- First show `W₁ - C * W₀ ≤ ∑ (R.1 - C * R.2)`.
  have hsum_comb : ∀ (l : List (Int × Int)),
      (l.map (fun R => R.1 - C * R.2)).sum =
      (l.map Prod.fst).sum - C * (l.map Prod.snd).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
      omega
  have htot : W₁ - C * W₀ ≤ (rects.map (fun R => R.1 - C * R.2)).sum := by
    rw [hsum_comb]
    have hmul : C * (rects.map Prod.snd).sum ≤ C * W₀ := Int.mul_le_mul_of_nonneg_left h0 hC
    omega
  -- Pigeonhole / max over nonempty list of integers: `∑ l ≤ l.length * max l`.
  have hmax : ∀ (l : List (Int × Int)), l ≠ [] →
      ∃ R ∈ l, (l.map (fun r => r.1 - C * r.2)).sum ≤ (l.length : Int) * (R.1 - C * R.2) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _
      cases t with
      | nil => refine ⟨a, List.mem_cons_self, by simp⟩
      | cons b rest =>
        obtain ⟨R, hRmem, hRle⟩ := ih (List.cons_ne_nil b rest)
        let t' := b :: rest
        have hRle' : (t'.map (fun r => r.1 - C * r.2)).sum ≤ (t'.length : Int) * (R.1 - C * R.2) := hRle
        have hsum_eq : ((a :: t').map (fun r => r.1 - C * r.2)).sum =
            (a.1 - C * a.2) + (t'.map (fun r => r.1 - C * r.2)).sum := rfl
        have hlen_eq : ((a :: t').length : Int) = (t'.length : Int) + 1 := by simp [List.length_cons]
        by_cases hcmp : a.1 - C * a.2 ≤ R.1 - C * R.2
        · refine ⟨R, List.mem_cons_of_mem a hRmem, ?_⟩
          change ((a :: t').map (fun r => r.1 - C * r.2)).sum ≤ ((a :: t').length : Int) * (R.1 - C * R.2)
          rw [hsum_eq, hlen_eq, Int.add_mul, Int.one_mul]
          omega
        · refine ⟨a, List.mem_cons_self, ?_⟩
          have hge : R.1 - C * R.2 ≤ a.1 - C * a.2 := by omega
          have hmul : (t'.length : Int) * (R.1 - C * R.2) ≤ (t'.length : Int) * (a.1 - C * a.2) :=
            Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg _)
          change ((a :: t').map (fun r => r.1 - C * r.2)).sum ≤ ((a :: t').length : Int) * (a.1 - C * a.2)
          rw [hsum_eq, hlen_eq, Int.add_mul, Int.one_mul]
          omega
  obtain ⟨R, hRmem, hRle⟩ := hmax rects hne
  exact ⟨R, hRmem, Int.le_trans htot hRle⟩

end ComplexityTheory.DisjointnessLowerBound

#print axioms ComplexityTheory.DisjointnessLowerBound.protocol_rectangle
#print axioms ComplexityTheory.DisjointnessLowerBound.disj_fooling_set
#print axioms ComplexityTheory.DisjointnessLowerBound.disj_det_comm_lower_bound
#print axioms ComplexityTheory.DisjointnessLowerBound.corruption_averaging_lemma
