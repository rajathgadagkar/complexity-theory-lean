/-
  Theorem 127: Rabin–Scott Powerset Construction & 2^k State Blowup Lower Bound (1959)
  ====================================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes both halves of Rabin–Scott (1959):
    1. Upper Bound (`rabin_scott_powerset_equiv`): Every `n`-state NFA is equivalent
       to a `2^n`-state DFA via the subset / powerset construction.
    2. Lower Bound (`nfa_to_dfa_exponential_lower_bound`): The canonical language
       `L_k = { w ∈ {0,1}* | k-th symbol from the end is 1 }` is recognized by a
       `(k + 1)`-state NFA, while every equivalent DFA requires at least `2^k` states.
-/

namespace ComplexityTheory.RabinScottPowerset

/-- Nondeterministic Finite Automaton over `Fin n` and alphabet `Alpha`. -/
structure NFA (n : Nat) (Alpha : Type) where
  start  : Fin n → Bool
  step   : Fin n → Alpha → Fin n → Bool
  accept : Fin n → Bool

/-- Deterministic Finite Automaton over state type `Q` and alphabet `Alpha`. -/
structure DFA (Q Alpha : Type) where
  start  : Q
  step   : Q → Alpha → Q
  accept : Q → Bool

def DFA.run {Q Alpha : Type} (D : DFA Q Alpha) : Q → List Alpha → Q
  | q, [] => q
  | q, a :: w => D.run (D.step q a) w

theorem DFA.run_append {Q Alpha : Type} (D : DFA Q Alpha) (q : Q) (u v : List Alpha) :
    D.run q (u ++ v) = D.run (D.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (D.step q a)

def DFA.Accepts {Q Alpha : Type} (D : DFA Q Alpha) (w : List Alpha) : Prop :=
  D.accept (D.run D.start w) = true

/-- Reachability of state `q` from state `p` in NFA `M` on word `w`. -/
inductive NFA.Reach {n : Nat} {Alpha : Type} (M : NFA n Alpha) :
    Fin n → List Alpha → Fin n → Prop where
  | refl (q) : NFA.Reach M q [] q
  | step {p r q a w} : M.step p a r = true → NFA.Reach M r w q → NFA.Reach M p (a :: w) q

def NFA.Accepts {n : Nat} {Alpha : Type} (M : NFA n Alpha) (w : List Alpha) : Prop :=
  ∃ q₀ q : Fin n, M.start q₀ = true ∧ M.Reach q₀ w q ∧ M.accept q = true

/-- Powerset (subset-construction) DFA whose state space is `Fin n → Bool` (size `2^n`). -/
def powersetDFA {n : Nat} {Alpha : Type} (M : NFA n Alpha) : DFA (Fin n → Bool) Alpha where
  start := M.start
  step := fun S a q => (List.finRange n).any (fun p => S p && M.step p a q)
  accept := fun S => (List.finRange n).any (fun q => S q && M.accept q)

theorem powerset_run_iff {n : Nat} {Alpha : Type} (M : NFA n Alpha)
    (S : Fin n → Bool) (w : List Alpha) (q : Fin n) :
    (powersetDFA M).run S w q = true ↔ ∃ p : Fin n, S p = true ∧ M.Reach p w q := by
  induction w generalizing S with
  | nil =>
    constructor
    · intro h; exact ⟨q, h, NFA.Reach.refl q⟩
    · rintro ⟨p, hp, hr⟩; cases hr; exact hp
  | cons a w ih =>
    simp only [DFA.run]
    rw [ih]
    constructor
    · rintro ⟨r, hrS, hreach⟩
      simp only [powersetDFA, List.any_eq_true, Bool.and_eq_true] at hrS
      obtain ⟨p, _, hpS, hstep⟩ := hrS
      exact ⟨p, hpS, NFA.Reach.step hstep hreach⟩
    · rintro ⟨p, hpS, hreach⟩
      cases hreach with
      | step hstep htail =>
        refine ⟨_, ?_, htail⟩
        simp only [powersetDFA, List.any_eq_true, Bool.and_eq_true]
        exact ⟨p, List.mem_finRange p, hpS, hstep⟩

/-- **Rabin–Scott Theorem (Upper Bound)**:
    The powerset DFA accepts the exact same language as the NFA `M`. -/
theorem rabin_scott_powerset_equiv {n : Nat} {Alpha : Type} (M : NFA n Alpha)
    (w : List Alpha) :
    (powersetDFA M).Accepts w ↔ M.Accepts w := by
  unfold DFA.Accepts NFA.Accepts
  simp only [powersetDFA, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨q, _, hrun, hacc⟩
    obtain ⟨q₀, hstart, hreach⟩ := (powerset_run_iff M M.start w q).mp hrun
    exact ⟨q₀, q, hstart, hreach, hacc⟩
  · rintro ⟨q₀, q, hstart, hreach, hacc⟩
    exact ⟨q, List.mem_finRange q, (powerset_run_iff M M.start w q).mpr ⟨q₀, hstart, hreach⟩, hacc⟩

/-! ### Exponential Lower Bound: `L_k = { w ∈ {0,1}* | k-th bit from the end is 1 }` -/

/-- `kthFromEnd k w` holds iff `w` has length ≥ `k` and the symbol at index `w.length - k` is `true`. -/
def kthFromEnd (k : Nat) (w : List Bool) : Prop :=
  ∃ u v : List Bool, w = u ++ (true :: v) ∧ v.length = k - 1

/-- The `(k + 1)`-state NFA recognizing `L_k` (for `k ≥ 1`):
    state `0` loops on `{0,1}` and guesses transition to state `1` on `true`,
    then counts `k - 1` steps to accepting state `k`. -/
def kthNFA (k : Nat) : NFA (k + 1) Bool where
  start := fun q => decide (q.val = 0)
  step := fun p a q =>
    (decide (p.val = 0) && decide (q.val = 0)) ||
    (decide (p.val = 0) && a && decide (q.val = 1)) ||
    (decide (1 ≤ p.val) && decide (q.val = p.val + 1))
  accept := fun q => decide (q.val = k)

theorem kthNFA_reach_from_pos (k : Nat) (p : Fin (k + 1)) (hp : 1 ≤ p.val) (v : List Bool) :
    (kthNFA k).Reach p v ⟨k, Nat.lt_succ_self k⟩ ↔ p.val + v.length = k := by
  induction v generalizing p with
  | nil =>
    constructor
    · intro h; cases h; simp
    · intro h; have : p = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by simpa using h); subst this; exact NFA.Reach.refl _
  | cons b v ih =>
    constructor
    · intro h
      cases h with
      | step hstep htail =>
        rename_i r
        simp only [kthNFA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
        rcases hstep with ((⟨hp0, _⟩ | ⟨⟨hp0, _⟩, _⟩) | ⟨_, hr⟩)
        · omega
        · omega
        · have hrec := (ih r (by omega)).mp htail
          simp; omega
    · intro h
      have hrlt : p.val + 1 < k + 1 := by simp at h; omega
      let r : Fin (k + 1) := ⟨p.val + 1, hrlt⟩
      have hstep : (kthNFA k).step p b r = true := by
        simp only [kthNFA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        right; exact ⟨hp, rfl⟩
      exact NFA.Reach.step hstep ((ih r (by simp [r])).mpr (by simp [r] at h ⊢; omega))

/-- The `(k + 1)`-state NFA `kthNFA k` recognizes `kthFromEnd k` for all `k ≥ 1`. -/
theorem kthNFA_accepts_iff (k : Nat) (hk : 1 ≤ k) (w : List Bool) :
    (kthNFA k).Accepts w ↔ kthFromEnd k w := by
  constructor
  · rintro ⟨q₀, q, hstart, hreach, hacc⟩
    simp only [kthNFA, decide_eq_true_eq] at hstart hacc
    have hq0 : q₀ = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hstart
    have hqf : q = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hacc
    subst hq0; subst hqf
    clear hstart hacc
    -- Induction on `hreach` while in state 0
    have aux : ∀ p (w' : List Bool), p.val = 0 →
        (kthNFA k).Reach p w' ⟨k, Nat.lt_succ_self k⟩ → kthFromEnd k w' := by
      intro p w' hp hr
      induction w' generalizing p with
      | nil =>
        cases hr; simp at hp; omega
      | cons a rest ih =>
        cases hr with
        | step hstep htail =>
          rename_i r
          simp only [kthNFA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hstep
          rcases hstep with ((⟨_, hr0⟩ | ⟨⟨_, ha⟩, hr1⟩) | ⟨hp1, _⟩)
          · obtain ⟨u, v, rfl, hv⟩ := ih r hr0 htail
            exact ⟨a :: u, v, rfl, hv⟩
          · subst ha
            have hlen := (kthNFA_reach_from_pos k r (by omega) rest).mp htail
            exact ⟨[], rest, rfl, by omega⟩
          · omega
    exact aux _ w rfl hreach
  · rintro ⟨u, v, rfl, hv⟩
    refine ⟨⟨0, Nat.zero_lt_succ k⟩, ⟨k, Nat.lt_succ_self k⟩, by simp [kthNFA], ?_, by simp [kthNFA]⟩
    have htail : (kthNFA k).Reach ⟨1, by omega⟩ v ⟨k, Nat.lt_succ_self k⟩ :=
      (kthNFA_reach_from_pos k ⟨1, by omega⟩ (Nat.le_refl 1) v).mpr (by dsimp; omega)
    have hmid : (kthNFA k).Reach ⟨0, Nat.zero_lt_succ k⟩ (true :: v) ⟨k, Nat.lt_succ_self k⟩ := by
      apply NFA.Reach.step _ htail
      simp [kthNFA]
    induction u with
    | nil => exact hmid
    | cons a u' ih =>
      apply NFA.Reach.step _ ih
      simp [kthNFA]

/-- Binary words of length `k` encoded from `Fin (2^k)`. -/
def bitWord : (k : Nat) → Nat → List Bool
  | 0, _ => []
  | k + 1, x => (x % 2 == 1) :: bitWord k (x / 2)

theorem bitWord_length (k x : Nat) : (bitWord k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [bitWord, ih]

theorem bitWord_ne_of_ne (k : Nat) (x y : Nat) (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hne : x ≠ y) :
    ∃ i : Nat, i < k ∧ (bitWord k x)[i]? ≠ (bitWord k y)[i]? := by
  induction k generalizing x y with
  | zero => simp at hx hy; omega
  | succ k ih =>
    by_cases hmod : x % 2 = y % 2
    · have hdiv_ne : x / 2 ≠ y / 2 := by omega
      have hx' : x / 2 < 2 ^ k := by rw [Nat.pow_succ] at hx; omega
      have hy' : y / 2 < 2 ^ k := by rw [Nat.pow_succ] at hy; omega
      obtain ⟨i, hi, hdiff⟩ := ih (x / 2) (y / 2) hx' hy' hdiv_ne
      exact ⟨i + 1, Nat.succ_lt_succ hi, by simpa [bitWord] using hdiff⟩
    · refine ⟨0, Nat.zero_lt_succ k, ?_⟩
      simp only [bitWord, List.getElem?_cons_zero]
      intro h
      have h' : (x % 2 == 1) = (y % 2 == 1) := by injection h
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
      · omega
      · simp [hx0, hy1] at h'
      · simp [hx1, hy0] at h'
      · omega

theorem kthFromEnd_append_zeros (k i : Nat) (w : List Bool) (hw : w.length = k) (hi : i < k) :
    kthFromEnd k (w ++ List.replicate i false) ↔ w[i]? = some true := by
  have hget : w = w.take i ++ (w[i]'(by omega)) :: w.drop (i + 1) := by
    have := List.take_append_drop i w
    have hdrop : w.drop i = (w[i]'(by omega)) :: w.drop (i + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at this
    exact this.symm
  constructor
  · rintro ⟨u, v, heq, hv⟩
    have hlen : (w ++ List.replicate i false).length = k + i := by simp [hw]
    have hulen : u.length = i := by
      have := congrArg List.length heq
      simp [hw, hv] at this; omega
    have h1 := congrArg (fun l => l[i]?) heq
    rw [List.getElem?_append_left (by omega)] at h1
    rw [List.getElem?_append_right (by omega)] at h1
    simp [hulen] at h1
    exact h1
  · intro htrue
    have hwi : w[i]'(by omega) = true := by
      rw [List.getElem?_eq_getElem (by omega)] at htrue
      injection htrue
    refine ⟨w.take i, w.drop (i + 1) ++ List.replicate i false, ?_, ?_⟩
    · have h1 : w ++ List.replicate i false = (w.take i ++ (w[i]'(by omega)) :: w.drop (i + 1)) ++ List.replicate i false :=
        congrArg (· ++ List.replicate i false) hget
      rw [h1, hwi]
      simp [List.append_assoc]
    · simp [hw]; omega

/-- Simple pigeonhole principle: an injective map `Fin A → Fin B` implies `A ≤ B`. -/
theorem inj_fin_le {A B : Nat} (f : Fin A → Fin B) (hinj : ∀ x y, f x = f y → x = y) : A ≤ B := by
  have hmap_nodup : ∀ (l : List (Fin A)), l.Nodup → (l.map f).Nodup := by
    intro l; induction l with
    | nil => intro _; exact List.nodup_nil
    | cons a t ih =>
      intro hnd; simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨?_, ih hnd.2⟩
      intro hmem; rw [List.mem_map] at hmem
      obtain ⟨b, hb, hfb⟩ := hmem
      have := hinj b a hfb; subst this; exact hnd.1 hb
  have hnodup : ((List.finRange A).map f).Nodup := hmap_nodup _ (List.nodup_finRange A)
  have hsub : ∀ z ∈ (List.finRange A).map f, z ∈ List.finRange B := fun z _ => List.mem_finRange z
  have hle : ((List.finRange A).map f).length ≤ (List.finRange B).length := by
    -- Induction on a nodup list whose elements lie in `l₂`
    have aux : ∀ (l₁ l₂ : List (Fin B)), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l₂ hnd hsub'
        rw [List.nodup_cons] at hnd
        have ha : a ∈ l₂ := hsub' a List.mem_cons_self
        obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
        have hsub_t : ∀ z ∈ t, z ∈ p ++ q := by
          intro z hz
          have hm := hsub' z (List.mem_cons_of_mem a hz)
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with hp | rfl | hq
          · exact Or.inl hp
          · exact absurd hz hnd.1
          · exact Or.inr hq
        have hrec := ih (p ++ q) hnd.2 hsub_t
        simp at hrec ⊢; omega
    exact aux _ _ hnodup hsub
  simpa using hle

/-- **Rabin–Scott Exponential Blowup Lower Bound**:
    Any DFA over `Fin m` recognizing `kthFromEnd k` (for `k ≥ 1`) must have `m ≥ 2^k`. -/
theorem nfa_to_dfa_exponential_lower_bound (k m : Nat)
    (D : DFA (Fin m) Bool)
    (hrec : ∀ w : List Bool, D.Accepts w ↔ kthFromEnd k w) :
    2 ^ k ≤ m := by
  let f : Fin (2 ^ k) → Fin m := fun x => D.run D.start (bitWord k x.val)
  apply inj_fin_le f
  intro x y hxy
  apply Classical.byContradiction
  intro hne
  have hval_ne : x.val ≠ y.val := fun h => hne (Fin.ext h)
  obtain ⟨i, hi, hdiff⟩ := bitWord_ne_of_ne k x.val y.val x.isLt y.isLt hval_ne
  have hacc_eq : D.Accepts (bitWord k x.val ++ List.replicate i false) ↔
      D.Accepts (bitWord k y.val ++ List.replicate i false) := by
    unfold DFA.Accepts
    rw [DFA.run_append, DFA.run_append]
    change D.accept (D.run (f x) (List.replicate i false)) = true ↔
      D.accept (D.run (f y) (List.replicate i false)) = true
    rw [hxy]
  rw [hrec, hrec,
      kthFromEnd_append_zeros k i (bitWord k x.val) (bitWord_length k x.val) hi,
      kthFromEnd_append_zeros k i (bitWord k y.val) (bitWord_length k y.val) hi] at hacc_eq
  have hxlen : i < (bitWord k x.val).length := by rw [bitWord_length]; exact hi
  have hylen : i < (bitWord k y.val).length := by rw [bitWord_length]; exact hi
  rw [List.getElem?_eq_getElem hxlen, List.getElem?_eq_getElem hylen] at hdiff hacc_eq
  cases hxval : (bitWord k x.val)[i] <;> cases hyval : (bitWord k y.val)[i] <;>
    simp [hxval, hyval] at hdiff hacc_eq

#print axioms rabin_scott_powerset_equiv
#print axioms kthNFA_accepts_iff
#print axioms nfa_to_dfa_exponential_lower_bound

end ComplexityTheory.RabinScottPowerset
