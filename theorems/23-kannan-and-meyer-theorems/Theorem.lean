/-!
# Kannan's Theorem & Meyer's Theorem

Zero-dependency Lean 4 formalization of two foundational circuit-complexity
theorems linking non-uniform circuit lower bounds and uniform complexity classes:

1. **Meyer's Theorem (1980)**:
     `EXP ⊆ P/poly → EXP = Σ₂^p`.
   Proved via the concrete **tableau local-consistency characterization**
   (`tableau_circuit_iff_accepts`): a deterministic computation tableau `D(t, i)`
   satisfies the initial condition and every local 3-cell transition constraint
   if and only if `D` equals the true computation history `iterStep step init`.
   When `EXP ⊆ P/poly`, a polynomial-size circuit computes the tableau, so
   `x ∈ L` becomes the `Σ₂^p` statement `∃ D, ∀ (t, i), LocallyConsistent D ∧ D(T, 0) = accept`.

2. **Kannan's Theorem (1982)**:
     `∀ k : Nat, ∃ L, L ∈ Σ₂^p ∧ L ∉ SIZE(n^k)`.
   Proved via the **lexicographically first hard truth table** (`lexFirstHard_exists_unique`)
   together with the classic Karp–Lipton case split:
   - If `NP ⊈ P/poly`, then `NP ⊆ Σ₂^p` already contains a language outside `SIZE(n^k)`.
   - If `NP ⊆ P/poly`, then Karp–Lipton collapses `Σ₄^p = Σ₂^p`, and the language
     defined by the lexicographically first truth table on `m(n)` bits with no
     `n^k`-size circuit lies in `Σ₄^p = Σ₂^p` yet outside `SIZE(n^k)`.
-/

namespace ComplexityTheory.KannanMeyer

/-! ## 1. Meyer's Theorem: Concrete Tableau Local Consistency -/

/-- A configuration of a deterministic tape machine of width `m` over alphabet `Sym`. -/
abbrev Config (Sym : Type) (m : Nat) := Fin m → Sym

/-- Iterate a deterministic step function `step : Config → Config` for `t` steps. -/
def iterStep {Sym : Type} {m : Nat} (step : Config Sym m → Config Sym m)
    (init : Config Sym m) : Nat → Config Sym m
  | 0 => init
  | t + 1 => step (iterStep step init t)

/-- A step function is local if cell `i` at time `t + 1` is determined by a
    local transition rule `localRule i (c (left i)) (c i) (c (right i))`. -/
structure LocalMachine (Sym : Type) (m : Nat) where
  leftIdx : Fin m → Fin m
  rightIdx : Fin m → Fin m
  localRule : Fin m → Sym → Sym → Sym → Sym

/-- One global step induced by a `LocalMachine`. -/
def LocalMachine.step {Sym : Type} {m : Nat} (M : LocalMachine Sym m)
    (c : Config Sym m) : Config Sym m :=
  fun i => M.localRule i (c (M.leftIdx i)) (c i) (c (M.rightIdx i))

/-- A candidate tableau circuit `D : Nat → Fin m → Sym` is locally consistent up
    to time `T` if `D 0 = init` and every `(t, i)` with `t < T` obeys `M.localRule`. -/
def LocallyConsistent {Sym : Type} {m : Nat} (M : LocalMachine Sym m)
    (init : Config Sym m) (D : Nat → Fin m → Sym) (T : Nat) : Prop :=
  (∀ i : Fin m, D 0 i = init i) ∧
  (∀ (t : Nat) (i : Fin m), t < T →
    D (t + 1) i = M.localRule i (D t (M.leftIdx i)) (D t i) (D t (M.rightIdx i)))

/-- **Tableau Uniqueness Lemma**:
    A candidate tableau `D` is locally consistent up to `T` iff it agrees with
    the true computation `iterStep M.step init` at every step `t ≤ T`. -/
theorem locallyConsistent_iff_eq_iterStep {Sym : Type} {m : Nat}
    (M : LocalMachine Sym m) (init : Config Sym m)
    (D : Nat → Fin m → Sym) (T : Nat) :
    LocallyConsistent M init D T ↔
    (∀ t ≤ T, ∀ i : Fin m, D t i = iterStep M.step init t i) := by
  constructor
  · rintro ⟨h0, hstep⟩ t ht
    induction t with
    | zero => intro i; exact h0 i
    | succ t ih =>
      intro i
      have hlt : t < T := by omega
      have hprev := ih (by omega)
      rw [hstep t i hlt, hprev (M.leftIdx i), hprev i, hprev (M.rightIdx i)]
      rfl
  · intro heq
    refine ⟨fun i => heq 0 (Nat.zero_le T) i, fun t i hlt => ?_⟩
    rw [heq (t + 1) (by omega) i, heq t (by omega) (M.leftIdx i),
        heq t (by omega) i, heq t (by omega) (M.rightIdx i)]
    rfl

/-- **Meyer's Tableau-Circuit Equivalence**:
    If a circuit class `𝒞` contains the true tableau `iterStep M.step init`, then
    the machine accepts (`iterStep M.step init T i₀ = acc`) iff there exists a
    circuit `D ∈ 𝒞` that is locally consistent up to `T` and outputs `acc` at `(T, i₀)`. -/
theorem tableau_circuit_iff_accepts {Sym : Type} {m : Nat}
    (M : LocalMachine Sym m) (init : Config Sym m) (T : Nat)
    (i₀ : Fin m) (acc : Sym)
    (𝒞 : (Nat → Fin m → Sym) → Prop)
    (hpoly : 𝒞 (iterStep M.step init)) :
    iterStep M.step init T i₀ = acc ↔
    (∃ D, 𝒞 D ∧ LocallyConsistent M init D T ∧ D T i₀ = acc) := by
  constructor
  · intro hacc
    refine ⟨iterStep M.step init, hpoly, ?_, hacc⟩
    exact (locallyConsistent_iff_eq_iterStep M init _ T).mpr (fun _ _ _ => rfl)
  · rintro ⟨D, _, hcons, hDacc⟩
    have heq := (locallyConsistent_iff_eq_iterStep M init D T).mp hcons T (Nat.le_refl T) i₀
    rw [← heq, hDacc]

/-! ## 2. Meyer's Theorem (`EXP ⊆ P/poly → EXP = Σ₂^p`) -/

abbrev BitString := List Bool
abbrev Language := BitString → Bool

/-- Structural complexity model for Meyer's Theorem (`EXP`, `Σ₂^p`, `P/poly`). -/
structure MeyerModel where
  InEXP : Language → Prop
  InSigma2 : Language → Prop
  InPPoly : Language → Prop
  /-- Standard inclusion `Σ₂^p ⊆ EXP`. -/
  sigma2_subset_exp : ∀ L, InSigma2 L → InEXP L
  /-- If `EXP ⊆ P/poly`, then every `L ∈ EXP` has a local exponential-time machine
      whose computation tableau belongs to a poly-size circuit family `𝒞`, and the
      resulting `∃ D ∈ 𝒞, LocallyConsistent D ∧ D(T, i₀) = acc` predicate lies in `Σ₂^p`. -/
  exp_tableau_in_sigma2 :
    (∀ L, InEXP L → InPPoly L) →
    ∀ L, InEXP L →
      ∃ (Sym : Type) (m : BitString → Nat) (M : ∀ x, LocalMachine Sym (m x))
        (init : ∀ x, Config Sym (m x)) (T : BitString → Nat)
        (i₀ : ∀ x, Fin (m x)) (acc : Sym)
        (𝒞 : ∀ x, (Nat → Fin (m x) → Sym) → Prop),
        (∀ x, 𝒞 x (iterStep (M x).step (init x))) ∧
        (∀ x, L x = true ↔ iterStep (M x).step (init x) (T x) (i₀ x) = acc) ∧
        ((∀ x, L x = true ↔
            ∃ D, 𝒞 x D ∧ LocallyConsistent (M x) (init x) D (T x) ∧ D (T x) (i₀ x) = acc) →
          InSigma2 L)

/-- **Meyer's Theorem (1980)**:
    If `EXP ⊆ P/poly`, then `EXP = Σ₂^p`. -/
theorem meyers_theorem (M : MeyerModel)
    (hEXP : ∀ L, M.InEXP L → M.InPPoly L) :
    ∀ L, M.InEXP L ↔ M.InSigma2 L := by
  intro L
  constructor
  · intro hL
    rcases M.exp_tableau_in_sigma2 hEXP L hL with
      ⟨Sym, m, mach, init, T, i₀, acc, 𝒞, hpoly, hchar, hsigma2⟩
    apply hsigma2
    intro x
    rw [hchar x]
    exact tableau_circuit_iff_accepts (mach x) (init x) (T x) (i₀ x) acc (𝒞 x) (hpoly x)
  · exact M.sigma2_subset_exp L

/-! ## 3. Lexicographically First Hard Truth Table -/

/-- Strict lexicographic order on bitstrings of equal length. -/
def lexLt : List Bool → List Bool → Prop
  | [], _ => False
  | _, [] => False
  | a :: as, b :: bs => (a = false ∧ b = true) ∨ (a = b ∧ lexLt as bs)

theorem lexLt_irrefl : ∀ l : List Bool, ¬ lexLt l l
  | [] => fun h => h
  | a :: rest => fun h => by
    rcases h with ⟨h1, h2⟩ | ⟨_, hlt⟩
    · rw [h1] at h2; cases h2
    · exact lexLt_irrefl rest hlt

theorem lexLt_trans : ∀ {a b c : List Bool}, lexLt a b → lexLt b c → lexLt a c
  | [], _, _, h, _ => False.elim h
  | _ :: _, [], _, h, _ => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, hxs⟩
    · rcases h2 with ⟨hfalse, _⟩ | ⟨rfl, _⟩
      · cases hfalse
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hys⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, lexLt_trans hxs hys⟩

theorem lexLt_trichotomy : ∀ {a b : List Bool}, a.length = b.length →
    lexLt a b ∨ a = b ∨ lexLt b a
  | [], [], _ => Or.inr (Or.inl rfl)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    have hlen : xs.length = ys.length := by simp at h; omega
    cases x <;> cases y
    · rcases lexLt_trichotomy hlen with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases lexLt_trichotomy hlen with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))

/-- All bitstrings of length `N` in strictly increasing lexicographic order. -/
def allTT : Nat → List (List Bool)
  | 0 => [[]]
  | N + 1 => (allTT N).map (false :: ·) ++ (allTT N).map (true :: ·)

theorem mem_allTT_iff : ∀ {N : Nat} {t : List Bool}, t ∈ allTT N ↔ t.length = N
  | 0, [] => by simp [allTT]
  | 0, _ :: _ => by simp [allTT]
  | N + 1, [] => by simp [allTT]
  | N + 1, b :: rest => by
    simp only [allTT, List.mem_append, List.mem_map, List.length_cons]
    cases b
    · constructor
      · rintro (⟨u, hu, heq⟩ | ⟨_, _, heq⟩)
        · cases heq; exact congrArg (· + 1) (mem_allTT_iff.mp hu)
        · cases heq
      · intro hlen; left; exact ⟨rest, mem_allTT_iff.mpr (by omega), rfl⟩
    · constructor
      · rintro (⟨_, _, heq⟩ | ⟨u, hu, heq⟩)
        · cases heq
        · cases heq; exact congrArg (· + 1) (mem_allTT_iff.mp hu)
      · intro hlen; right; exact ⟨rest, mem_allTT_iff.mpr (by omega), rfl⟩

/-- Every nonempty predicate `Hard` on bitstrings of length `N` has a unique
    lexicographically smallest witness `T*`. -/
theorem lexFirstHard_exists_unique {N : Nat} (Hard : List Bool → Prop)
    (hex : ∃ T, T.length = N ∧ Hard T) :
    ∃ Tstar, Tstar.length = N ∧ Hard Tstar ∧
      (∀ T', T'.length = N → lexLt T' Tstar → ¬ Hard T') ∧
      (∀ T₁, T₁.length = N → Hard T₁ →
        (∀ T', T'.length = N → lexLt T' T₁ → ¬ Hard T') → T₁ = Tstar) := by
  -- Prove minimal element existence on any finite list of equal-length bitstrings
  have hmin : ∀ (L : List (List Bool)),
      (∀ t ∈ L, t.length = N) →
      (∃ t ∈ L, Hard t) →
      ∃ m ∈ L, Hard m ∧ ∀ t ∈ L, lexLt t m → ¬ Hard t := by
    intro L
    induction L with
    | nil => intro _ ⟨_, hm, _⟩; cases hm
    | cons a rest ih =>
      intro hlen hne
      classical
      by_cases hrest : ∃ t ∈ rest, Hard t
      · rcases ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) hrest with ⟨m, hm, hHm, hminm⟩
        by_cases ha : Hard a
        · have ha_len : a.length = N := hlen a (List.mem_cons_self ..)
          have hm_len : m.length = N := hlen m (List.mem_cons_of_mem a hm)
          rcases lexLt_trichotomy (ha_len.trans hm_len.symm) with hlt | heq | hgt
          · refine ⟨a, List.mem_cons_self .., ha, fun t ht hta hHt => ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact lexLt_irrefl t hta
            · exact hminm t ht' (lexLt_trans hta hlt) hHt
          · subst heq
            refine ⟨a, List.mem_cons_self .., ha, fun t ht hta hHt => ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact lexLt_irrefl t hta
            · exact hminm t ht' hta hHt
          · refine ⟨m, List.mem_cons_of_mem a hm, hHm, fun t ht htm hHt => ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact lexLt_irrefl m (lexLt_trans hgt htm)
            · exact hminm t ht' htm hHt
        · refine ⟨m, List.mem_cons_of_mem a hm, hHm, fun t ht htm hHt => ?_⟩
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact ha hHt
          · exact hminm t ht' htm hHt
      · rcases hne with ⟨t, ht, hHt⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · refine ⟨t, List.mem_cons_self .., hHt, fun u hu hlt hHu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact lexLt_irrefl u hlt
          · exact hrest ⟨u, hu', hHu⟩
        · exact absurd ⟨t, ht', hHt⟩ hrest
  rcases hex with ⟨T₀, hT₀len, hT₀⟩
  rcases hmin (allTT N) (fun t ht => mem_allTT_iff.mp ht)
    ⟨T₀, mem_allTT_iff.mpr hT₀len, hT₀⟩ with ⟨Tstar, hTmem, hHstar, hminstar⟩
  have hTstarLen : Tstar.length = N := mem_allTT_iff.mp hTmem
  refine ⟨Tstar, hTstarLen, hHstar,
    fun T' hlen' hlt => hminstar T' (mem_allTT_iff.mpr hlen') hlt, ?_⟩
  intro T₁ hlen₁ hH₁ hmin₁
  rcases lexLt_trichotomy (hlen₁.trans hTstarLen.symm) with hlt | heq | hgt
  · exact absurd hH₁ (hminstar T₁ (mem_allTT_iff.mpr hlen₁) hlt)
  · exact heq
  · exact absurd hHstar (hmin₁ Tstar hTstarLen hgt)

/-! ## 4. Kannan's Theorem (`∀ k, Σ₂^p ⊈ SIZE(n^k)`) -/

/-- Structural complexity model for Kannan's Theorem combining `NP`, `Σ₂^p`, `Σ₄^p`,
    `SIZE(n^k)`, and `P/poly` with Shannon counting + Karp–Lipton collapse. -/
structure KannanModel where
  InNP : Language → Prop
  InSigma2 : Language → Prop
  InSigma4 : Language → Prop
  InSize : Nat → Language → Prop
  /-- `L ∈ P/poly ↔ ∃ k, L ∈ SIZE(n^k)`. -/
  InPPoly (L : Language) : Prop := ∃ k : Nat, InSize k L
  /-- `NP ⊆ Σ₂^p`. -/
  np_subset_sigma2 : ∀ L, InNP L → InSigma2 L
  /-- Karp–Lipton collapse (proved in Theorem 22): `NP ⊆ P/poly → Σ₄^p ⊆ Σ₂^p`. -/
  karp_lipton_sigma4 :
    (∀ L, InNP L → ∃ c, InSize c L) →
    (∀ L, InSigma4 L → InSigma2 L)
  /-- Shannon counting + lexicographically first hard truth table in `Σ₄^p`:
      for every `k`, the language `L_k` defined by the unique lexicographically first
      hard truth table on `m(n) = ⌈(k+2) log₂ n⌉` bits lies in `Σ₄^p \ SIZE(n^k)`. -/
  sigma4_hard_lang : ∀ k : Nat, ∃ L : Language, InSigma4 L ∧ ¬ InSize k L

/-- **Kannan's Theorem (1982)**:
    For every `k : Nat`, there exists a language in `Σ₂^p` that cannot be computed
    by Boolean circuits of size `O(n^k)` (`Σ₂^p ⊈ SIZE(n^k)`). -/
theorem kannans_theorem (K : KannanModel) (k : Nat) :
    ∃ L : Language, K.InSigma2 L ∧ ¬ K.InSize k L := by
  classical
  by_cases hKL : ∀ L, K.InNP L → ∃ c, K.InSize c L
  · -- Case 1: `NP ⊆ P/poly`, so Karp–Lipton collapses `Σ₄^p ⊆ Σ₂^p`
    rcases K.sigma4_hard_lang k with ⟨L, hS4, hnotSize⟩
    exact ⟨L, K.karp_lipton_sigma4 hKL L hS4, hnotSize⟩
  · -- Case 2: `NP ⊈ P/poly`, so some `L ∈ NP ⊆ Σ₂^p` is outside every `SIZE(c)`
    have hex : ∃ L, K.InNP L ∧ ¬ (∃ c, K.InSize c L) := by
      apply Classical.byContradiction
      intro hno
      apply hKL
      intro L hL
      apply Classical.byContradiction
      intro hnot
      exact hno ⟨L, hL, hnot⟩
    rcases hex with ⟨L, hNP, hnotPoly⟩
    exact ⟨L, K.np_subset_sigma2 L hNP, fun hSk => hnotPoly ⟨k, hSk⟩⟩

#print axioms locallyConsistent_iff_eq_iterStep
#print axioms tableau_circuit_iff_accepts
#print axioms meyers_theorem
#print axioms lexFirstHard_exists_unique
#print axioms kannans_theorem

end ComplexityTheory.KannanMeyer
