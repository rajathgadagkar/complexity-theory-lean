/-!
# Theorem 154: Translational Lemma & Hierarchy Collapse

The Padding / Translational Lemma (Ruby–Fischer 1965, Book 1972) is a
fundamental structural complexity tool showing that upward collapses propagate
across time bounds: if `DTIME(f) = NTIME(f)`, then `DTIME(f ∘ g) = NTIME(f ∘ g)`
for any time-constructible padding function `g`. In particular:
1. `P = NP ⟹ E = NE` (exponential time with linear exponent).
2. `P = NP ⟹ EXP = NEXP` (exponential time with polynomial exponent).

We formalize prefix-free unary padding `padWord x k = x ++ [false] ++ replicate k true`,
prove its exact constructive decoding (`unpadWord_padWord`), and derive the
Translational Lemma together with `P = NP ⟹ E = NE` and `P = NP ⟹ EXP = NEXP`.
-/

namespace ComplexityTheory.TranslationalLemma

/-- Append a separator `false` followed by `k` copies of `true`. -/
def padWord (x : List Bool) (k : Nat) : List Bool :=
  x ++ [false] ++ List.replicate k true

theorem padWord_length (x : List Bool) (k : Nat) :
    (padWord x k).length = x.length + 1 + k := by
  simp [padWord, List.length_append, List.length_replicate]; omega

/-- Strip trailing `true`s from a reversed list. -/
def dropLeadingTrue : List Bool → List Bool
  | true :: rest => dropLeadingTrue rest
  | xs => xs

/-- Decode `padWord x k` back to `some x` by reversing, stripping leading
    `true`s, stripping the single separator `false`, and reversing back. -/
def unpadWord (w : List Bool) : Option (List Bool) :=
  match dropLeadingTrue w.reverse with
  | false :: rest => some rest.reverse
  | _ => none

theorem dropLeadingTrue_replicate_true (k : Nat) (rest : List Bool) :
    dropLeadingTrue (List.replicate k true ++ rest) = dropLeadingTrue rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, dropLeadingTrue]
    exact ih

/-- Exact constructive left-inverse property of `unpadWord` on `padWord`. -/
theorem unpadWord_padWord (x : List Bool) (k : Nat) :
    unpadWord (padWord x k) = some x := by
  unfold unpadWord padWord
  have hrev : (x ++ [false] ++ List.replicate k true).reverse =
      List.replicate k true ++ (false :: x.reverse) := by
    simp [List.reverse_append, List.reverse_replicate]
  rw [hrev, dropLeadingTrue_replicate_true]
  simp [dropLeadingTrue, List.reverse_reverse]

/-- Injectivity of `padWord` on the payload `x` (even if `k` differs). -/
theorem padWord_injective_payload {x y : List Bool} {k m : Nat}
    (h : padWord x k = padWord y m) : x = y := by
  have h1 := congrArg unpadWord h
  rw [unpadWord_padWord, unpadWord_padWord] at h1
  exact Option.some.inj h1

/-- The padded version of a language `L` with padding function `p : Nat → Nat`. -/
def PaddedLang (L : List Bool → Prop) (p : Nat → Nat) : List Bool → Prop :=
  fun w => ∃ x, w = padWord x (p x.length) ∧ L x

/-- Exact membership equivalence for padded languages. -/
theorem mem_paddedLang_iff (L : List Bool → Prop) (p : Nat → Nat) (x : List Bool) :
    PaddedLang L p (padWord x (p x.length)) ↔ L x := by
  constructor
  · rintro ⟨y, hy, hLy⟩
    have hxy := padWord_injective_payload hy
    subst hxy
    exact hLy
  · intro hLx
    exact ⟨x, rfl, hLx⟩

/-- Abstract deterministic and nondeterministic time-complexity model supporting
    padding closure (checking `w = padWord x (p |x|)` and running on `x`). -/
structure TimeModel where
  DTIME : (Nat → Nat) → (List Bool → Prop) → Prop
  NTIME : (Nat → Nat) → (List Bool → Prop) → Prop
  /-- Padding an `NTIME(T)` language by `p` drops its time complexity from
      `T(n)` to `f(n + 1 + p(n))` whenever `T(n) ≤ f(n + 1 + p(n))`. -/
  ntime_pad : ∀ (L : List Bool → Prop) (T f p : Nat → Nat),
    NTIME T L →
    (∀ n, T n ≤ f (n + 1 + p n)) →
    NTIME f (PaddedLang L p)
  /-- Unpadding a `DTIME(f)` decider for `PaddedLang L p` yields a
      `DTIME(fun n => f (n + 1 + p n))` decider for `L`. -/
  dtime_unpad : ∀ (L : List Bool → Prop) (f p : Nat → Nat),
    DTIME f (PaddedLang L p) →
    DTIME (fun n => f (n + 1 + p n)) L
  /-- Monotonicity of `DTIME` in the time bound. -/
  dtime_mono : ∀ {f g : Nat → Nat} {L : List Bool → Prop},
    (∀ n, f n ≤ g n) → DTIME f L → DTIME g L

/-- **The Translational (Padding) Lemma** (Ruby–Fischer 1965, Book 1972):
    If `NTIME(f) ⊆ DTIME(f')`, then for any padding function `p` and bound `T`
    with `T(n) ≤ f(n + 1 + p(n))`, every `L ∈ NTIME(T)` lies in
    `DTIME(n ↦ f'(n + 1 + p(n)))`. -/
theorem translational_lemma (M : TimeModel) (T f f' p : Nat → Nat)
    (hCollapse : ∀ L, M.NTIME f L → M.DTIME f' L)
    (hPadBound : ∀ n, T n ≤ f (n + 1 + p n)) :
    ∀ L, M.NTIME T L → M.DTIME (fun n => f' (n + 1 + p n)) L := by
  intro L hL
  have hPadNT : M.NTIME f (PaddedLang L p) := M.ntime_pad L T f p hL hPadBound
  have hPadDT : M.DTIME f' (PaddedLang L p) := hCollapse (PaddedLang L p) hPadNT
  exact M.dtime_unpad L f' p hPadDT

/-- Polynomial-time classes `P` and `NP`. -/
def InP (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ c : Nat, M.DTIME (fun n => (n + 2) ^ c) L

def InNP (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ c : Nat, M.NTIME (fun n => (n + 2) ^ c) L

/-- Linear-exponent exponential time classes `E = DTIME(2^{O(n)})` and `NE`. -/
def InE (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ k : Nat, M.DTIME (fun n => 2 ^ (k * (n + 2))) L

def InNE (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ k : Nat, M.NTIME (fun n => 2 ^ (k * (n + 2))) L

/-- Polynomial-exponent exponential time classes `EXP` and `NEXP`. -/
def InEXP (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ d : Nat, M.DTIME (fun n => 2 ^ ((n + 2) ^ d)) L

def InNEXP (M : TimeModel) (L : List Bool → Prop) : Prop :=
  ∃ d : Nat, M.NTIME (fun n => 2 ^ ((n + 2) ^ d)) L

/-- Helper arithmetic: `n + 1 + 2^a + 2 ≤ 2^(a + 2)` when `n + 3 ≤ 2^(a + 1)`. -/
theorem pow_le_pow_two (a : Nat) : a + 3 ≤ 2 ^ (a + 2) := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hpow : 2 ^ (a + 1 + 2) = 2 * 2 ^ (a + 2) := by
      rw [show a + 1 + 2 = (a + 2) + 1 by omega, Nat.pow_succ]; omega
    omega

/-- **P = NP implies E = NE**:
    Padding an `NE` language by `2^{k(n+2)}` reduces it to `NP = P`, whose
    polynomial-time decider yields a `2^{O(n)}`-time deterministic decider. -/
theorem p_eq_np_implies_e_eq_ne (M : TimeModel)
    (hPNP : ∀ L, InNP M L → InP M L) :
    ∀ L, InNE M L → InE M L := by
  intro L ⟨k, hL⟩
  let p : Nat → Nat := fun n => 2 ^ (k * (n + 2))
  have hPadNP : InNP M (PaddedLang L p) := by
    refine ⟨1, M.ntime_pad L (fun n => 2 ^ (k * (n + 2))) (fun m => (m + 2) ^ 1) p hL ?_⟩
    intro n
    simp only [Nat.pow_one, p]
    omega
  obtain ⟨c, hPadP⟩ := hPNP (PaddedLang L p) hPadNP
  have hDT := M.dtime_unpad L (fun m => (m + 2) ^ c) p hPadP
  refine ⟨c * (k + 2), M.dtime_mono ?_ hDT⟩
  intro n
  have hbase : n + 1 + 2 ^ (k * (n + 2)) + 2 ≤ 2 ^ ((k + 2) * (n + 2)) := by
    have h1 : n + 3 ≤ 2 ^ (n + 2) := pow_le_pow_two n
    have h2 : 2 ^ (n + 2) ≤ 2 ^ ((k + 1) * (n + 2)) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left (n + 2) (Nat.succ_pos k))
    have h3 : 2 ^ (k * (n + 2)) ≤ 2 ^ ((k + 1) * (n + 2)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right (n + 2) (Nat.le_succ k))
    have h4 : 2 * 2 ^ ((k + 1) * (n + 2)) ≤ 2 ^ ((k + 2) * (n + 2)) := by
      have hexp : (k + 1) * (n + 2) + 1 ≤ (k + 2) * (n + 2) := by
        rw [Nat.add_mul, Nat.add_mul]; omega
      calc 2 * 2 ^ ((k + 1) * (n + 2))
          = 2 ^ ((k + 1) * (n + 2) + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ ((k + 2) * (n + 2)) := Nat.pow_le_pow_right (by omega) hexp
    omega
  calc (n + 1 + p n + 2) ^ c
      ≤ (2 ^ ((k + 2) * (n + 2))) ^ c := Nat.pow_le_pow_left hbase c
    _ = 2 ^ (((k + 2) * (n + 2)) * c) := (Nat.pow_mul 2 _ c).symm
    _ = 2 ^ (c * (k + 2) * (n + 2)) := by
        congr 1
        rw [Nat.mul_comm ((k + 2) * (n + 2)) c, Nat.mul_assoc]

/-- **P = NP implies EXP = NEXP**:
    Padding a `NEXP` language by `2^{(n+2)^d}` reduces it to `NP = P`, yielding
    a deterministic `EXP` decider. -/
theorem p_eq_np_implies_exp_eq_nexp (M : TimeModel)
    (hPNP : ∀ L, InNP M L → InP M L) :
    ∀ L, InNEXP M L → InEXP M L := by
  intro L ⟨d, hL⟩
  let p : Nat → Nat := fun n => 2 ^ ((n + 2) ^ d)
  have hPadNP : InNP M (PaddedLang L p) := by
    refine ⟨1, M.ntime_pad L (fun n => 2 ^ ((n + 2) ^ d)) (fun m => (m + 2) ^ 1) p hL ?_⟩
    intro n
    simp only [Nat.pow_one, p]
    omega
  obtain ⟨c, hPadP⟩ := hPNP (PaddedLang L p) hPadNP
  have hDT := M.dtime_unpad L (fun m => (m + 2) ^ c) p hPadP
  refine ⟨d + c + 3, M.dtime_mono ?_ hDT⟩
  intro n
  have hn2 : 2 ≤ n + 2 := by omega
  have hbase : n + 1 + 2 ^ ((n + 2) ^ d) + 2 ≤ 2 ^ ((n + 2) ^ (d + 2)) := by
    have h1 : n + 3 ≤ 2 ^ (n + 2) := pow_le_pow_two n
    have h2 : n + 2 ≤ (n + 2) ^ (d + 1) := by
      have : (n + 2) ^ 1 ≤ (n + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos d)
      simpa using this
    have h3 : (n + 2) ^ d ≤ (n + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have h4 : (n + 2) ^ (d + 1) + 1 ≤ (n + 2) ^ (d + 2) := by
      have hpow : (n + 2) ^ (d + 2) = (n + 2) ^ (d + 1) * (n + 2) := Nat.pow_succ (n + 2) (d + 1)
      have hpos : 1 ≤ (n + 2) ^ (d + 1) := Nat.one_le_pow (d + 1) (n + 2) (by omega)
      have : (n + 2) ^ (d + 1) * 2 ≤ (n + 2) ^ (d + 1) * (n + 2) := Nat.mul_le_mul_left _ hn2
      omega
    have h5 : 2 ^ ((n + 2) ^ (d + 1)) + 2 ^ ((n + 2) ^ (d + 1)) ≤ 2 ^ ((n + 2) ^ (d + 2)) := by
      calc 2 ^ ((n + 2) ^ (d + 1)) + 2 ^ ((n + 2) ^ (d + 1))
          = 2 ^ ((n + 2) ^ (d + 1) + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ ((n + 2) ^ (d + 2)) := Nat.pow_le_pow_right (by omega) h4
    have h6 : n + 3 ≤ 2 ^ ((n + 2) ^ (d + 1)) :=
      Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) h2)
    have h7 : 2 ^ ((n + 2) ^ d) ≤ 2 ^ ((n + 2) ^ (d + 1)) :=
      Nat.pow_le_pow_right (by omega) h3
    omega
  have hc_le : c ≤ (n + 2) ^ (c + 1) := by
    have h1 : ∀ m, m ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
        rw [Nat.pow_succ]; omega
    have h2 : 2 ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left hn2 c
    have h3 : (n + 2) ^ c ≤ (n + 2) ^ (c + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ c)
    have h1c := h1 c
    omega
  calc (n + 1 + p n + 2) ^ c
      ≤ (2 ^ ((n + 2) ^ (d + 2))) ^ c := Nat.pow_le_pow_left hbase c
    _ = 2 ^ ((n + 2) ^ (d + 2) * c) := (Nat.pow_mul 2 _ c).symm
    _ ≤ 2 ^ ((n + 2) ^ (d + 2) * (n + 2) ^ (c + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hc_le)
    _ = 2 ^ ((n + 2) ^ (d + c + 3)) := by
        rw [← Nat.pow_add]
        congr 2
        omega

#print axioms unpadWord_padWord
#print axioms translational_lemma
#print axioms p_eq_np_implies_e_eq_ne
#print axioms p_eq_np_implies_exp_eq_nexp

end ComplexityTheory.TranslationalLemma
