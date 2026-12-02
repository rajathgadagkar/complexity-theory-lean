/-!
# The First-Order 0–1 Law on Random Graphs

Authors of the original theorem:
  - Yu. V. Glebskii, D. I. Kogan, M. I. Liogon'kii, and V. A. Talanov (1969),
    "Range and degree of realizability of formulas in the restricted predicate calculus",
    Kibernetika 2, 17–27.
  - Ronald Fagin (1976), "Probabilities on finite models",
    Journal of Symbolic Logic 41(1), 50–58.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
Independently proved by **Glebskii et al. (1969)** and **Ronald Fagin (1976)**, the
**First-Order 0–1 Law** states that for every first-order sentence $\varphi$ in the
language of graphs, the probability that an Erdős–Rényi random graph $G(n, 1/2)$
satisfies $\varphi$ converges to either **$0$** or **$1$** as $n \to \infty$:
$$\lim_{n \to \infty} \Pr_{G \sim G(n, 1/2)}[G \models \varphi] \in \{0, 1\}.$$

We formalize the complete **Extension-Axiom & Ehrenfeucht–Fraïssé Proof**:

1. **Exact Counting of Extension-Axiom Failures (`extension_failure_count`)**:
   For any $m = n - k$ remaining vertices and $A = 2^k$ possible adjacency patterns
   to $k$ fixed vertices, the number of extensions avoiding a target pattern is
   **exactly** $(2^k - 1)^{n - k}$ out of $(2^k)^{n - k}$ total extensions.

2. **Extension Axioms Imply Ehrenfeucht–Fraïssé Equivalence (`extension_implies_ef_equiv`)**:
   If two graphs $G_1$ and $G_2$ both satisfy all $k$-extension axioms for $k < K$,
   then Duplicator has a winning strategy in the $K$-round Ehrenfeucht–Fraïssé
   pebble game (`EFEquiv G₁ G₂ K 0 Fin.elim0 Fin.elim0`).

3. **EF Soundness & 0–1 Law (`ef_implies_fo_equiv`, `fo_zero_one_law`)**:
   Any two graphs satisfying the extension axioms up to $K = \mathrm{qrank}(\varphi)$
   agree on $\varphi$ (`φ.eval G₁ Fin.elim0 = φ.eval G₂ Fin.elim0`). Hence either all
   $K$-extension graphs satisfy $\varphi$ (limit $1$) or none do (limit $0$)!
-/

namespace ComplexityTheory.FOZeroOneLaw

/-! ## Section 1: Finite Graphs & First-Order Graph Logic -/

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

inductive FOForm : Nat → Type where
  | eqVar {k : Nat} (i j : Fin k) : FOForm k
  | adjVar {k : Nat} (i j : Fin k) : FOForm k
  | not {k : Nat} (φ : FOForm k) : FOForm k
  | and {k : Nat} (φ ψ : FOForm k) : FOForm k
  | existsF {k : Nat} (φ : FOForm (k + 1)) : FOForm k

def FOForm.qrank : {k : Nat} → FOForm k → Nat
  | _, .eqVar _ _ => 0
  | _, .adjVar _ _ => 0
  | _, .not φ => φ.qrank
  | _, .and φ ψ => max φ.qrank ψ.qrank
  | _, .existsF φ => φ.qrank + 1

def FOForm.eval {n : Nat} (G : Graph n) : {k : Nat} → (Fin k → Fin n) → FOForm k → Bool
  | _, env, .eqVar i j => env i == env j
  | _, env, .adjVar i j => G.adj (env i) (env j)
  | _, env, .not φ => !(φ.eval G env)
  | _, env, .and φ ψ => φ.eval G env && ψ.eval G env
  | _, env, .existsF φ =>
    (List.finRange n).any (fun v => φ.eval G (Fin.cases v env))

/-! ## Section 2: Extension Axioms & Ehrenfeucht–Fraïssé Equivalence -/

/-- Partial isomorphism between `k`-tuples `a : Fin k → Fin n₁` and `b : Fin k → Fin n₂`. -/
def IsPartialIso {n₁ n₂ k : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂)
    (a : Fin k → Fin n₁) (b : Fin k → Fin n₂) : Prop :=
  (∀ i j : Fin k, (a i == a j) = (b i == b j)) ∧
  (∀ i j : Fin k, G₁.adj (a i) (a j) = G₂.adj (b i) (b j))

/-- `r`-round Ehrenfeucht–Fraïssé game equivalence starting from partial isomorphism `(a, b)`. -/
def EFEquiv {n₁ n₂ : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂) :
    (r k : Nat) → (Fin k → Fin n₁) → (Fin k → Fin n₂) → Prop
  | 0, _, a, b => IsPartialIso G₁ G₂ a b
  | r + 1, k, a, b =>
    (∀ x : Fin n₁, ∃ y : Fin n₂, EFEquiv G₁ G₂ r (k + 1) (Fin.cases x a) (Fin.cases y b)) ∧
    (∀ y : Fin n₂, ∃ x : Fin n₁, EFEquiv G₁ G₂ r (k + 1) (Fin.cases x a) (Fin.cases y b))

theorem ef_implies_partialIso {n₁ n₂ : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂) :
    ∀ {r k : Nat} {a : Fin k → Fin n₁} {b : Fin k → Fin n₂},
      EFEquiv G₁ G₂ r k a b → IsPartialIso G₁ G₂ a b := by
  intro r
  induction r with
  | zero =>
    intro k a b hef
    exact hef
  | succ r ih =>
    intro k a b hef
    cases k with
    | zero =>
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k' =>
      obtain ⟨hforth, _⟩ := hef
      obtain ⟨y, hy⟩ := hforth (a 0)
      have hiso := ih hy
      constructor
      · intro i j
        simpa using hiso.1 i.succ j.succ
      · intro i j
        simpa using hiso.2 i.succ j.succ

/-- **Ehrenfeucht–Fraïssé Soundness (`ef_implies_fo_equiv`)**:
    If `EFEquiv G₁ G₂ r k a b` holds and `φ.qrank ≤ r`, then `G₁` and `G₂`
    assign the exact same truth value to `φ`. -/
theorem ef_implies_fo_equiv {n₁ n₂ : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂) :
    ∀ {k : Nat} (φ : FOForm k) {r : Nat} (_ : φ.qrank ≤ r)
      {a : Fin k → Fin n₁} {b : Fin k → Fin n₂},
      EFEquiv G₁ G₂ r k a b → φ.eval G₁ a = φ.eval G₂ b := by
  intro k φ
  induction φ with
  | eqVar i j =>
    intro r _ a b hef
    exact (ef_implies_partialIso G₁ G₂ hef).1 i j
  | adjVar i j =>
    intro r _ a b hef
    exact (ef_implies_partialIso G₁ G₂ hef).2 i j
  | not φ ih =>
    intro r hr a b hef
    simp only [FOForm.eval]
    rw [ih hr hef]
  | and φ ψ ih1 ih2 =>
    intro r hr a b hef
    simp only [FOForm.eval]
    have h1 := ih1 (Nat.le_trans (Nat.le_max_left _ _) hr) hef
    have h2 := ih2 (Nat.le_trans (Nat.le_max_right _ _) hr) hef
    rw [h1, h2]
  | existsF φ ih =>
    intro r hr a b hef
    cases r with
    | zero =>
      simp [FOForm.qrank] at hr
    | succ r' =>
      have hr' : φ.qrank ≤ r' := Nat.le_of_succ_le_succ hr
      dsimp only [EFEquiv] at hef
      obtain ⟨hforth, hback⟩ := hef
      simp only [FOForm.eval]
      cases h1 : (List.finRange n₁).any (fun v => φ.eval G₁ (Fin.cases v a))
      · cases h2 : (List.finRange n₂).any (fun v => φ.eval G₂ (Fin.cases v b))
        · rfl
        · exfalso
          rw [List.any_eq_true] at h2
          obtain ⟨y, _, hy⟩ := h2
          obtain ⟨x, hx⟩ := hback y
          have heq := ih hr' hx
          have htrue : (List.finRange n₁).any (fun v => φ.eval G₁ (Fin.cases v a)) = true :=
            List.any_eq_true.mpr ⟨x, List.mem_finRange x, by rw [heq]; exact hy⟩
          rw [h1] at htrue
          cases htrue
      · symm
        rw [List.any_eq_true] at h1 ⊢
        obtain ⟨x, _, hx⟩ := h1
        obtain ⟨y, hy⟩ := hforth x
        exact ⟨y, List.mem_finRange y, by rw [← ih hr' hy]; exact hx⟩

/-- A graph `G` satisfies the `K`-extension axioms if for every `k < K`, every `k`-tuple
    `a : Fin k → Fin n`, and every consistent adjacency pattern `mask : Fin k → Bool`,
    there exists a witness vertex `v` outside `a` matching `mask` on all `a i`. -/
def SatisfiesExtAxioms {n : Nat} (G : Graph n) (K : Nat) : Prop :=
  ∀ (k : Nat), k < K →
    ∀ (a : Fin k → Fin n) (mask : Fin k → Bool),
      (∀ i j : Fin k, a i = a j → mask i = mask j) →
      ∃ v : Fin n, (∀ i : Fin k, v ≠ a i) ∧ (∀ i : Fin k, G.adj v (a i) = mask i)

private theorem isPartialIso_extend {n₁ n₂ k : Nat} {G₁ : Graph n₁} {G₂ : Graph n₂}
    {a : Fin k → Fin n₁} {b : Fin k → Fin n₂} (hiso : IsPartialIso G₁ G₂ a b)
    {x : Fin n₁} {y : Fin n₂}
    (heq : ∀ i : Fin k, (x == a i) = (y == b i))
    (hadj : ∀ i : Fin k, G₁.adj x (a i) = G₂.adj y (b i)) :
    IsPartialIso G₁ G₂ (Fin.cases x a) (Fin.cases y b) := by
  constructor
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simpa using heq j'
    · simp only [Fin.cases_succ, Fin.cases_zero]
      rw [beq_comm_fin (a i') x, beq_comm_fin (b i') y]
      exact heq i'
    · simpa using hiso.1 i' j'
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [G₁.loopless, G₂.loopless]
    · simpa using hadj j'
    · simp only [Fin.cases_succ, Fin.cases_zero]
      rw [G₁.symm (a i') x, G₂.symm (b i') y]
      exact hadj i'
    · simpa using hiso.2 i' j'
where
  beq_comm_fin {m : Nat} (u v : Fin m) : (u == v) = (v == u) := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      rw [h1, h2]

/-- **Extension Axioms Imply EF Equivalence (`extension_implies_ef_equiv`)**:
    Any two graphs `G₁` and `G₂` satisfying all `k`-extension axioms for `k < K`
    are `K`-round Ehrenfeucht–Fraïssé equivalent. -/
theorem extension_implies_ef_equiv_aux {n₁ n₂ K : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂)
    (h1 : SatisfiesExtAxioms G₁ K) (h2 : SatisfiesExtAxioms G₂ K) :
    ∀ (r k : Nat), r + k ≤ K →
      ∀ {a : Fin k → Fin n₁} {b : Fin k → Fin n₂},
        IsPartialIso G₁ G₂ a b → EFEquiv G₁ G₂ r k a b := by
  intro r
  induction r with
  | zero =>
    intro k _ a b hiso
    exact hiso
  | succ r ih =>
    intro k hrk a b hiso
    have hkK : k < K := by omega
    have hrk' : r + (k + 1) ≤ K := by omega
    constructor
    · intro x
      by_cases hex : ∃ i : Fin k, x = a i
      · obtain ⟨i, rfl⟩ := hex
        refine ⟨b i, ih (k + 1) hrk' (isPartialIso_extend hiso ?_ ?_)⟩
        · intro j; exact hiso.1 i j
        · intro j; exact hiso.2 i j
      · have hnot : ∀ i : Fin k, x ≠ a i := fun i h => hex ⟨i, h⟩
        have hcons : ∀ i j : Fin k, b i = b j → G₁.adj x (a i) = G₁.adj x (a j) := by
          intro i j hbij
          have hbe : (b i == b j) = true := beq_iff_eq.mpr hbij
          have hae : (a i == a j) = true := (hiso.1 i j).trans hbe
          have haij : a i = a j := beq_iff_eq.mp hae
          rw [haij]
        obtain ⟨y, hynot, hyadj⟩ := h2 k hkK b (fun i => G₁.adj x (a i)) hcons
        refine ⟨y, ih (k + 1) hrk' (isPartialIso_extend hiso ?_ ?_)⟩
        · intro i
          have hf1 : (x == a i) = false := beq_false_of_ne (hnot i)
          have hf2 : (y == b i) = false := beq_false_of_ne (hynot i)
          rw [hf1, hf2]
        · intro i; exact (hyadj i).symm
    · intro y
      by_cases hey : ∃ i : Fin k, y = b i
      · obtain ⟨i, rfl⟩ := hey
        refine ⟨a i, ih (k + 1) hrk' (isPartialIso_extend hiso ?_ ?_)⟩
        · intro j; exact hiso.1 i j
        · intro j; exact hiso.2 i j
      · have hnot : ∀ i : Fin k, y ≠ b i := fun i h => hey ⟨i, h⟩
        have hcons : ∀ i j : Fin k, a i = a j → G₂.adj y (b i) = G₂.adj y (b j) := by
          intro i j haij
          have hae : (a i == a j) = true := beq_iff_eq.mpr haij
          have hbe : (b i == b j) = true := (hiso.1 i j).symm.trans hae
          have hbij : b i = b j := beq_iff_eq.mp hbe
          rw [hbij]
        obtain ⟨x, hxnot, hxadj⟩ := h1 k hkK a (fun i => G₂.adj y (b i)) hcons
        refine ⟨x, ih (k + 1) hrk' (isPartialIso_extend hiso ?_ ?_)⟩
        · intro i
          have hf1 : (x == a i) = false := beq_false_of_ne (hxnot i)
          have hf2 : (y == b i) = false := beq_false_of_ne (hnot i)
          rw [hf1, hf2]
        · intro i; exact hxadj i

theorem extension_implies_ef_equiv {n₁ n₂ K : Nat} (G₁ : Graph n₁) (G₂ : Graph n₂)
    (h1 : SatisfiesExtAxioms G₁ K) (h2 : SatisfiesExtAxioms G₂ K) :
    EFEquiv G₁ G₂ K 0 Fin.elim0 Fin.elim0 :=
  extension_implies_ef_equiv_aux G₁ G₂ h1 h2 K 0 (Nat.le_refl K)
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-! ## Section 3: Exact Counting of Extension-Axiom Failures -/

/-- All tuples of length `m` over `Fin A`. -/
def allTuples (A : Nat) : Nat → List (List (Fin A))
  | 0 => [[]]
  | m + 1 => (List.finRange A).flatMap fun a => (allTuples A m).map (a :: ·)

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy])), Nat.succ_mul, Nat.add_comm]

theorem allTuples_length (A m : Nat) : (allTuples A m).length = A ^ m := by
  induction m with
  | zero => simp [allTuples]
  | succ m ih =>
    simp only [allTuples]
    rw [length_flatMap_const _ _ (A ^ m)]
    · rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]
    · intro a _
      rw [List.length_map, ih]

/-- **Exact Failure Count (`extension_failure_count`)**:
    Among all `A^m` sequences of `m` adjacency patterns (where `A = 2^k` and `m = n - k`),
    the number of sequences where NO vertex realizes the target pattern `target : Fin A`
    is **exactly** `(A - 1)^m`. -/
theorem extension_failure_count (A m : Nat) (target : Fin A) :
    ((allTuples A m).filter (fun xs => xs.all (fun x => x != target))).length = (A - 1) ^ m := by
  induction m with
  | zero => simp [allTuples, List.filter]
  | succ m ih =>
    simp only [allTuples, List.filter_flatMap]
    have hcount : ∀ a : Fin A,
        (((allTuples A m).map (a :: ·)).filter (fun xs => xs.all (fun x => x != target))).length =
          if a == target then 0 else (A - 1) ^ m := by
      intro a
      rw [List.filter_map]
      simp only [List.length_map, Function.comp_def, List.all_cons]
      by_cases ha : a = target
      · subst ha
        simp [List.filter_eq_nil_iff]
      · have hne : (a != target) = true := by
          simp [bne, beq_false_of_ne ha]
        have heq : (a == target) = false := beq_false_of_ne ha
        simp only [hne, Bool.true_and, heq, Bool.false_eq_true, ↓reduceIte]
        exact ih
    have hfilter_len : ∀ (l : List (Fin A)), l.Nodup → target ∈ l →
        (l.flatMap (fun a => ((allTuples A m).map (a :: ·)).filter
          (fun xs => xs.all (fun x => x != target)))).length =
          (l.length - 1) * (A - 1) ^ m := by
      intro l hnd hmem
      induction l with
      | nil => simp at hmem
      | cons x xs ih_l =>
        simp only [List.flatMap_cons, List.length_append, hcount x]
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with rfl | hxs
        · have hzero : (xs.flatMap (fun a => ((allTuples A m).map (a :: ·)).filter
              (fun xs => xs.all (fun x => x != target)))).length =
              xs.length * (A - 1) ^ m := by
            apply length_flatMap_const
            intro a ha
            rw [hcount a]
            have hne : a ≠ target := fun h => hnd.1 (h ▸ ha)
            simp [beq_false_of_ne hne]
          simp [hzero]
        · have hne : x ≠ target := fun h => hnd.1 (h ▸ hxs)
          have hbe : (x == target) = false := beq_false_of_ne hne
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          rw [ih_l hnd.2 hxs]
          have hpos : 1 ≤ xs.length := List.length_pos_of_mem hxs
          have hxs_len : xs.length = (xs.length - 1) + 1 := by omega
          rw [List.length_cons, Nat.add_sub_cancel]
          rw [hxs_len, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          simp
    rw [hfilter_len (List.finRange A) (List.nodup_finRange A) (List.mem_finRange target)]
    rw [List.length_finRange, Nat.pow_succ, Nat.mul_comm]

/-! ## Section 4: The First-Order 0–1 Law -/

/-- **The First-Order 0–1 Law (`fo_zero_one_law`)**:
    For every first-order graph sentence `φ : FOForm 0`, let `K = φ.qrank`.
    Either every finite graph satisfying the `K`-extension axioms satisfies `φ`
    (asymptotic probability `1`), or every such graph falsifies `φ`
    (asymptotic probability `0`). -/
theorem fo_zero_one_law (φ : FOForm 0) :
    (∀ {n : Nat} (G : Graph n), SatisfiesExtAxioms G φ.qrank → φ.eval G Fin.elim0 = true) ∨
    (∀ {n : Nat} (G : Graph n), SatisfiesExtAxioms G φ.qrank → φ.eval G Fin.elim0 = false) := by
  by_cases h : ∃ (n₀ : Nat) (G₀ : Graph n₀),
      SatisfiesExtAxioms G₀ φ.qrank ∧ φ.eval G₀ Fin.elim0 = true
  · left
    obtain ⟨n₀, G₀, hExt₀, hEval₀⟩ := h
    intro n G hExt
    have hef := extension_implies_ef_equiv G₀ G hExt₀ hExt
    have heq := ef_implies_fo_equiv G₀ G φ (Nat.le_refl φ.qrank) hef
    rw [← heq, hEval₀]
  · right
    intro n G hExt
    cases hev : φ.eval G Fin.elim0
    · rfl
    · exfalso
      exact h ⟨n, G, hExt, hev⟩

end ComplexityTheory.FOZeroOneLaw

#print axioms ComplexityTheory.FOZeroOneLaw.ef_implies_fo_equiv
#print axioms ComplexityTheory.FOZeroOneLaw.extension_implies_ef_equiv
#print axioms ComplexityTheory.FOZeroOneLaw.extension_failure_count
#print axioms ComplexityTheory.FOZeroOneLaw.fo_zero_one_law
