/-
  Theorem 126: Kleene's Theorem (DFA ↔ Regular Expressions, 1956)
  ================================================================
  Zero-dependency pure Lean 4 formalization (`leanprover/lean4:v4.36.0`).

  Formalizes both directions of Kleene's characterization of regular languages:
    1. DFA → Regex (`kleene_dfa_to_regex`): State-elimination dynamic programming
       `kleeneRegex M k i j` recognizing all strings taking state `i` to `j`
       using only intermediate states `< k`.
    2. Regex → ε-NFA (`kleene_regex_to_enfa`): Thompson-style structural closure
       of finite ε-NFAs under `empty`, `eps`, `char`, `union`, `concat`, and `star`.
-/

namespace ComplexityTheory.KleenesTheorem

/-- Regular expressions over an alphabet `Alpha`. -/
inductive Regex (Alpha : Type) where
  | empty  : Regex Alpha
  | eps    : Regex Alpha
  | char   : Alpha → Regex Alpha
  | union  : Regex Alpha → Regex Alpha → Regex Alpha
  | concat : Regex Alpha → Regex Alpha → Regex Alpha
  | star   : Regex Alpha → Regex Alpha

/-- Language semantics of a regular expression. -/
inductive Regex.Matches {Alpha : Type} : Regex Alpha → List Alpha → Prop where
  | eps : Regex.Matches .eps []
  | char (a : Alpha) : Regex.Matches (.char a) [a]
  | unionL {r₁ r₂ w} : Regex.Matches r₁ w → Regex.Matches (.union r₁ r₂) w
  | unionR {r₁ r₂ w} : Regex.Matches r₂ w → Regex.Matches (.union r₁ r₂) w
  | concat {r₁ r₂ w₁ w₂} :
      Regex.Matches r₁ w₁ → Regex.Matches r₂ w₂ →
      Regex.Matches (.concat r₁ r₂) (w₁ ++ w₂)
  | starNil {r} : Regex.Matches (.star r) []
  | starCons {r w₁ w₂} :
      Regex.Matches r w₁ → Regex.Matches (.star r) w₂ →
      Regex.Matches (.star r) (w₁ ++ w₂)

/-- Union of a list of regular expressions. -/
def Regex.unionList {Alpha : Type} : List (Regex Alpha) → Regex Alpha
  | [] => .empty
  | r :: rs => .union r (Regex.unionList rs)

theorem Regex.matches_unionList {Alpha : Type} (rs : List (Regex Alpha)) (w : List Alpha) :
    (Regex.unionList rs).Matches w ↔ ∃ r ∈ rs, r.Matches w := by
  induction rs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | cons r rs ih =>
    constructor
    · intro h
      cases h with
      | unionL h1 => exact ⟨r, List.mem_cons_self, h1⟩
      | unionR h2 =>
        obtain ⟨r', hr', hm⟩ := ih.mp h2
        exact ⟨r', List.mem_cons_of_mem r hr', hm⟩
    · rintro ⟨r', hr', hm⟩
      rcases List.mem_cons.mp hr' with rfl | hmem
      · exact Regex.Matches.unionL hm
      · exact Regex.Matches.unionR (ih.mpr ⟨r', hmem, hm⟩)

/-- Deterministic Finite Automaton over state set `Q` and alphabet `Alpha`. -/
structure DFA (Q Alpha : Type) where
  start  : Q
  step   : Q → Alpha → Q
  accept : Q → Bool

/-- Run a DFA from state `q` on word `w`. -/
def DFA.run {Q Alpha : Type} (M : DFA Q Alpha) : Q → List Alpha → Q
  | q, [] => q
  | q, a :: w => M.run (M.step q a) w

theorem DFA.run_append {Q Alpha : Type} (M : DFA Q Alpha) (q : Q) (u v : List Alpha) :
    M.run q (u ++ v) = M.run (M.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

def DFA.Accepts {Q Alpha : Type} (M : DFA Q Alpha) (w : List Alpha) : Prop :=
  M.accept (M.run M.start w) = true

/-- `PathThrough M k i j w` holds iff running `M` from `i` on `w` ends at `j`
    and every strict intermediate state has index `< k`. -/
def PathThrough {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha) (k : Nat)
    (i j : Fin n) (w : List Alpha) : Prop :=
  M.run i w = j ∧
  ∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → (M.run i u).val < k

/-- Single-step regex between `i` and `j` over finite alphabet list `alph`. -/
def baseRegex {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha) (alph : List Alpha)
    (i j : Fin n) : Regex Alpha :=
  let charRegs := (alph.filter (fun a => decide (M.step i a = j))).map Regex.char
  if i = j then .union .eps (Regex.unionList charRegs) else Regex.unionList charRegs

/-- Kleene's state-elimination dynamic programming regex `R(i, j, k)`. -/
def kleeneRegex {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha) (alph : List Alpha) :
    Nat → Fin n → Fin n → Regex Alpha
  | 0, i, j => baseRegex M alph i j
  | k + 1, i, j =>
    if hk : k < n then
      let qk : Fin n := ⟨k, hk⟩
      .union (kleeneRegex M alph k i j)
        (.concat (kleeneRegex M alph k i qk)
          (.concat (.star (kleeneRegex M alph k qk qk))
            (kleeneRegex M alph k qk j)))
    else
      kleeneRegex M alph k i j

theorem baseRegex_iff {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    (alph : List Alpha) (halph : ∀ a : Alpha, a ∈ alph) (i j : Fin n) (w : List Alpha) :
    (baseRegex M alph i j).Matches w ↔ PathThrough M 0 i j w := by
  have hchar : (Regex.unionList ((alph.filter (fun a => decide (M.step i a = j))).map Regex.char)).Matches w ↔
      ∃ a : Alpha, w = [a] ∧ M.step i a = j := by
    rw [Regex.matches_unionList]
    constructor
    · rintro ⟨r, hr, hm⟩
      rw [List.mem_map] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      rw [List.mem_filter] at ha
      cases hm
      exact ⟨a, rfl, of_decide_eq_true ha.2⟩
    · rintro ⟨a, rfl, hstep⟩
      refine ⟨.char a, ?_, Regex.Matches.char a⟩
      rw [List.mem_map]
      exact ⟨a, List.mem_filter.mpr ⟨halph a, decide_eq_true hstep⟩, rfl⟩
  constructor
  · intro hm
    unfold baseRegex at hm
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hm
      cases hm with
      | unionL heps =>
        cases heps
        refine ⟨rfl, ?_⟩
        intro u v hu _ huv
        cases u with
        | nil => exact absurd rfl hu
        | cons _ _ => cases huv
      | unionR hcr =>
        obtain ⟨a, rfl, hstep⟩ := hchar.mp hcr
        refine ⟨hstep, ?_⟩
        intro u v hu hv huv
        cases u with
        | nil => exact absurd rfl hu
        | cons _ xs =>
          cases xs with
          | nil =>
            cases v with
            | nil => exact absurd rfl hv
            | cons _ _ => cases huv
          | cons _ _ => cases huv
    · simp only [hij, ↓reduceIte] at hm
      obtain ⟨a, rfl, hstep⟩ := hchar.mp hm
      refine ⟨hstep, ?_⟩
      intro u v hu hv huv
      cases u with
      | nil => exact absurd rfl hu
      | cons _ xs =>
        cases xs with
        | nil =>
          cases v with
          | nil => exact absurd rfl hv
          | cons _ _ => cases huv
        | cons _ _ => cases huv
  · rintro ⟨hrun, hinter⟩
    cases w with
    | nil =>
      have hij : i = j := hrun
      unfold baseRegex
      simp only [hij, ↓reduceIte]
      exact Regex.Matches.unionL Regex.Matches.eps
    | cons a rest =>
      cases rest with
      | nil =>
        have hstep : M.step i a = j := hrun
        have hm := hchar.mpr ⟨a, rfl, hstep⟩
        unfold baseRegex
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; exact Regex.Matches.unionR hm
        · simp only [hij, ↓reduceIte]; exact hm
      | cons b rest' =>
        have hlt := hinter [a] (b :: rest') (by simp) (by simp) rfl
        exact absurd hlt (Nat.not_lt_zero _)

theorem pathThrough_mono {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    {k : Nat} {i j : Fin n} {w : List Alpha} :
    PathThrough M k i j w → PathThrough M (k + 1) i j w := by
  rintro ⟨hrun, hinter⟩
  exact ⟨hrun, fun u v hu hv huv => Nat.lt_succ_of_lt (hinter u v hu hv huv)⟩

theorem list_split_eq {Alpha : Type} {u v w₁ w₂ : List Alpha}
    (h : u ++ v = w₁ ++ w₂) :
    (u = w₁ ∧ v = w₂) ∨
    (∃ m, m ≠ [] ∧ u ++ m = w₁ ∧ m ++ w₂ = v) ∨
    (∃ m, m ≠ [] ∧ w₁ ++ m = u ∧ m ++ v = w₂) := by
  induction u generalizing w₁ with
  | nil =>
    cases w₁ with
    | nil => left; exact ⟨rfl, h⟩
    | cons a t => right; left; exact ⟨a :: t, by simp, rfl, h.symm⟩
  | cons a u' ih =>
    cases w₁ with
    | nil => right; right; exact ⟨a :: u', by simp, rfl, h⟩
    | cons b t =>
      simp only [List.cons_append] at h
      injection h with hab htail
      subst hab
      rcases ih htail with ⟨rfl, rfl⟩ | ⟨m, hm, h1, h2⟩ | ⟨m, hm, h1, h2⟩
      · left; exact ⟨rfl, rfl⟩
      · right; left; exact ⟨m, hm, by simp [h1], h2⟩
      · right; right; exact ⟨m, hm, by simp [h1], h2⟩

theorem pathThrough_concat {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    {k : Nat} (hk : k < n) {i j : Fin n} {w₁ w₂ : List Alpha}
    (h1 : PathThrough M (k + 1) i ⟨k, hk⟩ w₁)
    (h2 : PathThrough M (k + 1) ⟨k, hk⟩ j w₂) :
    PathThrough M (k + 1) i j (w₁ ++ w₂) := by
  refine ⟨by rw [DFA.run_append, h1.1, h2.1], ?_⟩
  intro u v hu hv huv
  rcases list_split_eq huv with ⟨rfl, rfl⟩ | ⟨m, hm, h1', _⟩ | ⟨m, hm, h1', h2'⟩
  · rw [h1.1]; exact Nat.lt_succ_self k
  · exact h1.2 u m hu hm h1'
  · rw [← h1', DFA.run_append, h1.1]
    exact h2.2 m v hm hv h2'

/-- Counting visits to state `k` at strict intermediate positions in `w`. -/
def visitsK {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha) (k : Nat) (i : Fin n) :
    List Alpha → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
    let q' := M.step i a
    (if q'.val = k then 1 else 0) + visitsK M k q' (b :: rest)

theorem visitsK_zero_no_hit {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    (k : Nat) (u v : List Alpha) (i : Fin n)
    (hu : u ≠ []) (hv : v ≠ []) (h0 : visitsK M k i (u ++ v) = 0) :
    (M.run i u).val ≠ k := by
  induction u generalizing i with
  | nil => exact absurd rfl hu
  | cons a u' ih =>
    cases u' with
    | nil =>
      cases v with
      | nil => exact absurd rfl hv
      | cons b v' =>
        simp only [List.cons_append, List.nil_append, visitsK] at h0
        simp only [DFA.run]
        intro heq
        simp only [heq, ↓reduceIte] at h0
        omega
    | cons b u'' =>
      simp only [List.cons_append, visitsK] at h0
      have hsub : visitsK M k (M.step i a) ((b :: u'') ++ v) = 0 := by
        change visitsK M k (M.step i a) (b :: (u'' ++ v)) = 0; omega
      exact ih (M.step i a) (by simp) hsub

theorem pathThrough_zero_visits {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    {k : Nat} {i j : Fin n} {w : List Alpha}
    (h : PathThrough M (k + 1) i j w) (hv : visitsK M k i w = 0) :
    PathThrough M k i j w := by
  refine ⟨h.1, ?_⟩
  intro u v hu hv' huv
  have hlt := h.2 u v hu hv' huv
  subst huv
  have hne := visitsK_zero_no_hit M k u v i hu hv' hv
  omega

theorem split_first_visit {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    {k : Nat} (hk : k < n) {i j : Fin n} {w : List Alpha}
    (h : PathThrough M (k + 1) i j w) (hpos : 0 < visitsK M k i w) :
    ∃ u v, u ≠ [] ∧ v ≠ [] ∧ u ++ v = w ∧
      PathThrough M k i ⟨k, hk⟩ u ∧
      PathThrough M (k + 1) ⟨k, hk⟩ j v ∧
      visitsK M k ⟨k, hk⟩ v < visitsK M k i w := by
  induction w generalizing i with
  | nil => simp [visitsK] at hpos
  | cons a rest ih =>
    cases rest with
    | nil => simp [visitsK] at hpos
    | cons b rest' =>
      by_cases hstep : (M.step i a).val = k
      · have hq : M.step i a = ⟨k, hk⟩ := Fin.ext hstep
        refine ⟨[a], b :: rest', by simp, by simp, rfl, ?_, ?_, ?_⟩
        · refine ⟨hq, ?_⟩
          intro u v hu hv huv
          cases u with
          | nil => exact absurd rfl hu
          | cons _ xs =>
            cases xs with
            | nil => cases v <;> cases huv <;> exact absurd rfl hv
            | cons _ _ => cases huv
        · refine ⟨by simpa [DFA.run, hq] using h.1, ?_⟩
          intro u v hu hv huv
          have := h.2 (a :: u) v (by simp) hv (by simp [huv])
          simpa [DFA.run, hq] using this
        · simp only [visitsK, hq, ↓reduceIte]; omega
      · have hpos' : 0 < visitsK M k (M.step i a) (b :: rest') := by
          simp only [visitsK, hstep, ↓reduceIte] at hpos; omega
        have h' : PathThrough M (k + 1) (M.step i a) j (b :: rest') := by
          refine ⟨h.1, ?_⟩
          intro u v hu hv huv
          have := h.2 (a :: u) v (by simp) hv (by simp [huv])
          simpa [DFA.run] using this
        obtain ⟨u, v, hu, hv, huv, hpu, hpv, hdec⟩ := ih h' hpos'
        refine ⟨a :: u, v, by simp, hv, by simp [huv], ?_, hpv, ?_⟩
        · refine ⟨hpu.1, ?_⟩
          intro u₁ v₁ hu₁ hv₁ huv₁
          cases u₁ with
          | nil => exact absurd rfl hu₁
          | cons x xs =>
            have hxa : x = a := by injection huv₁
            have hxs : xs ++ v₁ = u := by injection huv₁
            subst hxa
            cases xs with
            | nil =>
              have hlt : (M.step i x).val < k + 1 :=
                h.2 [x] (b :: rest') (by simp) (by simp) rfl
              simp only [DFA.run]; omega
            | cons y ys =>
              exact hpu.2 (y :: ys) v₁ (by simp) hv₁ hxs
        · simp only [visitsK, hstep, ↓reduceIte]; omega

/-- Core state-elimination equivalence: `kleeneRegex M alph k i j` matches
    precisely the words in `PathThrough M k i j`. -/
theorem kleeneRegex_iff {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    (alph : List Alpha) (halph : ∀ a : Alpha, a ∈ alph) :
    ∀ k (i j : Fin n) (w : List Alpha),
      (kleeneRegex M alph k i j).Matches w ↔ PathThrough M k i j w := by
  intro k
  induction k with
  | zero => exact baseRegex_iff M alph halph
  | succ k ih =>
    intro i j w
    unfold kleeneRegex
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      let qk : Fin n := ⟨k, hk⟩
      constructor
      · intro hm
        cases hm with
        | unionL h1 => exact pathThrough_mono M ((ih i j w).mp h1)
        | unionR h2 =>
          cases h2 with
          | concat hpre hrest =>
            cases hrest with
            | concat hstar hsuf =>
              have hpre' : PathThrough M (k + 1) i qk _ := pathThrough_mono M ((ih i qk _).mp hpre)
              have hsuf' : PathThrough M (k + 1) qk j _ := pathThrough_mono M ((ih qk j _).mp hsuf)
              have hstar' : ∀ w_s, (Regex.star (kleeneRegex M alph k qk qk)).Matches w_s →
                  PathThrough M (k + 1) qk qk w_s := by
                intro w_s hms
                generalize hreg : Regex.star (kleeneRegex M alph k qk qk) = R at hms
                induction hms with
                | starNil =>
                  refine ⟨rfl, ?_⟩
                  intro u v hu _ huv; cases u <;> cases huv; exact absurd rfl hu
                | starCons hhead _ _ ihs =>
                  injection hreg with hr
                  subst hr
                  exact pathThrough_concat M hk (pathThrough_mono M ((ih qk qk _).mp hhead)) (ihs rfl)
                | _ => cases hreg
              exact pathThrough_concat M hk hpre' (pathThrough_concat M hk (hstar' _ hstar) hsuf')
      · intro hp
        suffices hgen : ∀ m (i' : Fin n) (w' : List Alpha),
            visitsK M k i' w' ≤ m → PathThrough M (k + 1) i' j w' →
            (i' = i → (Regex.union (kleeneRegex M alph k i j)
              (.concat (kleeneRegex M alph k i qk)
                (.concat (.star (kleeneRegex M alph k qk qk))
                  (kleeneRegex M alph k qk j)))).Matches w') ∧
            (i' = qk → (Regex.concat (.star (kleeneRegex M alph k qk qk))
              (kleeneRegex M alph k qk j)).Matches w') by
          exact (hgen (visitsK M k i w) i w (Nat.le_refl _) hp).1 rfl
        intro m
        induction m with
        | zero =>
          intro i' w' hm hp'
          have hv0 : visitsK M k i' w' = 0 := Nat.eq_zero_of_le_zero hm
          have hp0 : PathThrough M k i' j w' := pathThrough_zero_visits M hp' hv0
          constructor
          · intro hi; subst hi
            exact Regex.Matches.unionL ((ih i' j w').mpr hp0)
          · intro hq; subst hq
            have hcat := Regex.Matches.concat (@Regex.Matches.starNil _ (kleeneRegex M alph k qk qk)) ((ih qk j w').mpr hp0)
            simpa using hcat
        | succ m ihm =>
          intro i' w' hm hp'
          by_cases hv0 : visitsK M k i' w' = 0
          · exact ihm i' w' (by omega) hp'
          · have hpos : 0 < visitsK M k i' w' := Nat.pos_of_ne_zero hv0
            obtain ⟨u, v, _, _, rfl, hpu, hpv, hdec⟩ := split_first_visit M hk hp' hpos
            have hrec := (ihm qk v (by dsimp [qk]; omega) hpv).2 rfl
            constructor
            · intro hi; subst hi
              exact Regex.Matches.unionR (Regex.Matches.concat ((ih i' qk u).mpr hpu) hrec)
            · intro hq; subst hq
              cases hrec with
              | concat hst hsuf =>
                rw [← List.append_assoc]
                exact Regex.Matches.concat (Regex.Matches.starCons ((ih qk qk u).mpr hpu) hst) hsuf
    · simp only [hk, ↓reduceDIte]
      rw [ih i j w]
      constructor
      · exact pathThrough_mono M
      · rintro ⟨hrun, _⟩
        exact ⟨hrun, fun u _ _ _ _ => Nat.lt_of_lt_of_le (M.run i u).isLt (Nat.le_of_not_lt hk)⟩

/-- **Kleene's Theorem (Direction 1: DFA → Regex)**:
    Every DFA over `Fin n` and a finite alphabet `alph` has an equivalent regular expression. -/
theorem kleene_dfa_to_regex {n : Nat} {Alpha : Type} (M : DFA (Fin n) Alpha)
    (alph : List Alpha) (halph : ∀ a : Alpha, a ∈ alph) :
    ∃ r : Regex Alpha, ∀ w : List Alpha, r.Matches w ↔ M.Accepts w := by
  let accStates := (List.finRange n).filter (fun q => M.accept q)
  refine ⟨Regex.unionList (accStates.map (fun q => kleeneRegex M alph n M.start q)), ?_⟩
  intro w
  rw [Regex.matches_unionList]
  constructor
  · rintro ⟨r, hr, hm⟩
    rw [List.mem_map] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    rw [List.mem_filter] at hq
    have hp := (kleeneRegex_iff M alph halph n M.start q w).mp hm
    unfold DFA.Accepts
    rw [hp.1]
    exact hq.2
  · intro hacc
    let q := M.run M.start w
    have hq : q ∈ accStates := List.mem_filter.mpr ⟨List.mem_finRange q, hacc⟩
    refine ⟨kleeneRegex M alph n M.start q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    rw [kleeneRegex_iff M alph halph n M.start q w]
    exact ⟨rfl, fun u _ _ _ _ => (M.run M.start u).isLt⟩

/-- Finite ε-NFA over `Fin n` and alphabet `Alpha`. -/
structure ENFA (Alpha : Type) where
  numStates : Nat
  start     : Fin numStates
  accept    : Fin numStates
  epsStep   : Fin numStates → Fin numStates → Prop
  charStep  : Fin numStates → Alpha → Fin numStates → Prop

/-- Reachability in an ε-NFA on word `w`. -/
inductive ENFA.Run {Alpha : Type} (N : ENFA Alpha) : Fin N.numStates → List Alpha → Fin N.numStates → Prop where
  | refl (q) : ENFA.Run N q [] q
  | eps {q₁ q₂ q₃ w} : N.epsStep q₁ q₂ → ENFA.Run N q₂ w q₃ → ENFA.Run N q₁ w q₃
  | step {q₁ q₂ q₃ a w} : N.charStep q₁ a q₂ → ENFA.Run N q₂ w q₃ → ENFA.Run N q₁ (a :: w) q₃

def ENFA.Accepts {Alpha : Type} (N : ENFA Alpha) (w : List Alpha) : Prop :=
  N.Run N.start w N.accept

theorem ENFA.run_trans {Alpha : Type} (N : ENFA Alpha) {q₁ q₂ q₃ : Fin N.numStates} {u v : List Alpha}
    (h1 : N.Run q₁ u q₂) (h2 : N.Run q₂ v q₃) : N.Run q₁ (u ++ v) q₃ := by
  induction h1 with
  | refl _ => exact h2
  | eps he _ ih => exact ENFA.Run.eps he (ih h2)
  | step hc _ ih => exact ENFA.Run.step hc (ih h2)

theorem ENFA.no_out_run {Alpha : Type} (N : ENFA Alpha) (q : Fin N.numStates)
    (heps : ∀ r, ¬ N.epsStep q r) (hchar : ∀ a r, ¬ N.charStep q a r)
    {w : List Alpha} {t : Fin N.numStates} (hr : N.Run q w t) : w = [] ∧ t = q := by
  cases hr with
  | refl => exact ⟨rfl, rfl⟩
  | eps he _ => exact absurd he (heps _)
  | step hc _ => exact absurd hc (hchar _ _)

/-- **Kleene's Theorem (Direction 2: Regex → ε-NFA, Thompson's Construction)**:
    Every regular expression is recognized by a finite ε-NFA whose accept state has
    no outgoing transitions and differs from its start state. -/
theorem kleene_regex_to_enfa {Alpha : Type} (r : Regex Alpha) :
    ∃ N : ENFA Alpha,
      (∀ q, ¬ N.epsStep N.accept q) ∧
      (∀ q a, ¬ N.charStep N.accept a q) ∧
      (N.start ≠ N.accept) ∧
      (∀ w, N.Accepts w ↔ r.Matches w) := by
  induction r with
  | empty =>
    let N : ENFA Alpha := ⟨2, ⟨0, by omega⟩, ⟨1, by omega⟩, fun _ _ => False, fun _ _ _ => False⟩
    refine ⟨N, by intro q h; exact h, by intro q a h; exact h,
      fun h => by have := congrArg Fin.val h; simp [N] at this, ?_⟩
    intro w; constructor
    · intro h; cases h with
      | eps he => exact absurd he id
      | step hc => exact absurd hc id
    · intro h; cases h
  | eps =>
    let N : ENFA Alpha := ⟨2, ⟨0, by omega⟩, ⟨1, by omega⟩, fun p q => p.val = 0 ∧ q.val = 1, fun _ _ _ => False⟩
    have hna : ∀ q, ¬ N.epsStep N.accept q := fun q h => by simp [N] at h
    have hnac : ∀ q a, ¬ N.charStep N.accept a q := fun _ _ h => h
    refine ⟨N, hna, hnac, fun h => by have := congrArg Fin.val h; simp [N] at this, ?_⟩
    intro w; constructor
    · intro h
      cases h with
      | eps he hrest =>
        have hq : _ = N.accept := Fin.ext he.2
        rw [hq] at hrest
        obtain ⟨rfl, _⟩ := ENFA.no_out_run N N.accept hna (fun a r => hnac r a) hrest
        exact Regex.Matches.eps
      | step hc => exact absurd hc id
    · intro h; cases h
      exact ENFA.Run.eps ⟨rfl, rfl⟩ (ENFA.Run.refl _)
  | char a =>
    let N : ENFA Alpha := ⟨2, ⟨0, by omega⟩, ⟨1, by omega⟩, fun _ _ => False,
      fun p c q => p.val = 0 ∧ c = a ∧ q.val = 1⟩
    have hna : ∀ q, ¬ N.epsStep N.accept q := fun _ h => h
    have hnac : ∀ q c, ¬ N.charStep N.accept c q := fun _ _ h => by simp [N] at h
    refine ⟨N, hna, hnac, fun h => by have := congrArg Fin.val h; simp [N] at this, ?_⟩
    intro w; constructor
    · intro h
      cases h with
      | eps he => exact absurd he id
      | step hc hrest =>
        obtain ⟨_, hca, hq1⟩ := hc
        subst hca
        have hq : _ = N.accept := Fin.ext hq1
        rw [hq] at hrest
        obtain ⟨rfl, _⟩ := ENFA.no_out_run N N.accept hna (fun c r => hnac r c) hrest
        exact Regex.Matches.char _
    · intro h; cases h
      exact ENFA.Run.step ⟨rfl, rfl, rfl⟩ (ENFA.Run.refl _)
  | union r₁ r₂ ih₁ ih₂ =>
    obtain ⟨N₁, _, _, _, hacc₁⟩ := ih₁
    obtain ⟨N₂, _, _, _, hacc₂⟩ := ih₂
    let n₁ := N₁.numStates
    let n₂ := N₂.numStates
    let total := 2 + n₁ + n₂
    let sNew : Fin total := ⟨0, by omega⟩
    let aNew : Fin total := ⟨1, by omega⟩
    let lift₁ (q : Fin n₁) : Fin total := ⟨2 + q.val, by omega⟩
    let lift₂ (q : Fin n₂) : Fin total := ⟨2 + n₁ + q.val, by omega⟩
    let N : ENFA Alpha := {
      numStates := total
      start := sNew
      accept := aNew
      epsStep := fun p q =>
        (p = sNew ∧ (q = lift₁ N₁.start ∨ q = lift₂ N₂.start)) ∨
        ((p = lift₁ N₁.accept ∨ p = lift₂ N₂.accept) ∧ q = aNew) ∨
        (∃ p₁ q₁, p = lift₁ p₁ ∧ q = lift₁ q₁ ∧ N₁.epsStep p₁ q₁) ∨
        (∃ p₂ q₂, p = lift₂ p₂ ∧ q = lift₂ q₂ ∧ N₂.epsStep p₂ q₂)
      charStep := fun p c q =>
        (∃ p₁ q₁, p = lift₁ p₁ ∧ q = lift₁ q₁ ∧ N₁.charStep p₁ c q₁) ∨
        (∃ p₂ q₂, p = lift₂ p₂ ∧ q = lift₂ q₂ ∧ N₂.charStep p₂ c q₂)
    }
    have hlift₁_ne_s : ∀ q, lift₁ q ≠ sNew := fun q h => by have := congrArg Fin.val h; simp [lift₁, sNew] at this
    have hlift₂_ne_s : ∀ q, lift₂ q ≠ sNew := fun q h => by have := congrArg Fin.val h; simp [lift₂, sNew] at this
    have hlift₁_ne_a : ∀ q, lift₁ q ≠ aNew := fun q h => by have := congrArg Fin.val h; simp [lift₁, aNew] at this; omega
    have hlift₂_ne_a : ∀ q, lift₂ q ≠ aNew := fun q h => by have := congrArg Fin.val h; simp [lift₂, aNew] at this; omega
    have hlift_disj : ∀ q₁ q₂, lift₁ q₁ ≠ lift₂ q₂ := fun q₁ q₂ h => by
      have := congrArg Fin.val h; simp [lift₁, lift₂] at this; omega
    have hlift₁_inj : ∀ {p q}, lift₁ p = lift₁ q → p = q := fun h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [lift₁] at this; omega
    have hlift₂_inj : ∀ {p q}, lift₂ p = lift₂ q → p = q := fun h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [lift₂] at this; omega
    have hna : ∀ q, ¬ N.epsStep aNew q := by
      intro q he
      rcases he with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨p₁, _, hp, _, _⟩ | ⟨p₂, _, hp, _, _⟩
      · have := congrArg Fin.val hp; simp [sNew, aNew] at this
      · rcases hp with hp | hp
        · exact hlift₁_ne_a _ hp.symm
        · exact hlift₂_ne_a _ hp.symm
      · exact hlift₁_ne_a p₁ hp.symm
      · exact hlift₂_ne_a p₂ hp.symm
    have hnac : ∀ q a, ¬ N.charStep aNew a q := by
      intro q a hc
      rcases hc with ⟨p₁, _, hp, _, _⟩ | ⟨p₂, _, hp, _, _⟩
      · exact hlift₁_ne_a p₁ hp.symm
      · exact hlift₂_ne_a p₂ hp.symm
    have hrun₁_to : ∀ p q w, N₁.Run p w q → N.Run (lift₁ p) w (lift₁ q) := by
      intro p q w hr
      induction hr with
      | refl _ => exact ENFA.Run.refl _
      | eps he _ ih => exact ENFA.Run.eps (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, he⟩))) ih
      | step hc _ ih => exact ENFA.Run.step (Or.inl ⟨_, _, rfl, rfl, hc⟩) ih
    have hrun₂_to : ∀ p q w, N₂.Run p w q → N.Run (lift₂ p) w (lift₂ q) := by
      intro p q w hr
      induction hr with
      | refl _ => exact ENFA.Run.refl _
      | eps he _ ih => exact ENFA.Run.eps (Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, he⟩))) ih
      | step hc _ ih => exact ENFA.Run.step (Or.inr ⟨_, _, rfl, rfl, hc⟩) ih
    have hrun_from : ∀ x w y, N.Run x w y → y = aNew →
        (∀ p, x = lift₁ p → N₁.Run p w N₁.accept) ∧
        (∀ p, x = lift₂ p → N₂.Run p w N₂.accept) := by
      intro x w y hr
      induction hr with
      | refl q =>
        intro hy; subst hy
        exact ⟨fun p hp => absurd hp.symm (hlift₁_ne_a p), fun p hp => absurd hp.symm (hlift₂_ne_a p)⟩
      | eps he hrest ih =>
        intro hy; subst hy
        constructor
        · intro p hp; subst hp
          rcases he with ⟨hs, _⟩ | ⟨hfin, rfl⟩ | ⟨p₁, q₁, hp1, rfl, he1⟩ | ⟨p₂, _, hp2, _, _⟩
          · exact absurd hs (hlift₁_ne_s p)
          · rcases hfin with h1 | h2
            · have hpacc := hlift₁_inj h1; subst hpacc
              obtain ⟨rfl, _⟩ := ENFA.no_out_run N aNew hna (fun a r => hnac r a) hrest
              exact ENFA.Run.refl _
            · exact absurd h2 (hlift_disj p _)
          · have := hlift₁_inj hp1; subst this
            exact ENFA.Run.eps he1 ((ih rfl).1 q₁ rfl)
          · exact absurd hp2 (hlift_disj p p₂)
        · intro p hp; subst hp
          rcases he with ⟨hs, _⟩ | ⟨hfin, rfl⟩ | ⟨p₁, _, hp1, _, _⟩ | ⟨p₂, q₂, hp2, rfl, he2⟩
          · exact absurd hs (hlift₂_ne_s p)
          · rcases hfin with h1 | h2
            · exact absurd h1.symm (hlift_disj _ p)
            · have hpacc := hlift₂_inj h2; subst hpacc
              obtain ⟨rfl, _⟩ := ENFA.no_out_run N aNew hna (fun a r => hnac r a) hrest
              exact ENFA.Run.refl _
          · exact absurd hp1.symm (hlift_disj p₁ p)
          · have := hlift₂_inj hp2; subst this
            exact ENFA.Run.eps he2 ((ih rfl).2 q₂ rfl)
      | step hc _ ih =>
        intro hy; subst hy
        constructor
        · intro p hp; subst hp
          rcases hc with ⟨p₁, q₁, hp1, rfl, hc1⟩ | ⟨p₂, _, hp2, _, _⟩
          · have := hlift₁_inj hp1; subst this
            exact ENFA.Run.step hc1 ((ih rfl).1 q₁ rfl)
          · exact absurd hp2 (hlift_disj p p₂)
        · intro p hp; subst hp
          rcases hc with ⟨p₁, _, hp1, _, _⟩ | ⟨p₂, q₂, hp2, rfl, hc2⟩
          · exact absurd hp1.symm (hlift_disj p₁ p)
          · have := hlift₂_inj hp2; subst this
            exact ENFA.Run.step hc2 ((ih rfl).2 q₂ rfl)
    refine ⟨N, hna, hnac, fun h => by have := congrArg Fin.val h; simp [sNew, aNew] at this, ?_⟩
    intro w; constructor
    · intro h
      cases h with
      | eps he hrest =>
        rcases he with ⟨_, hq⟩ | ⟨hp, _⟩ | ⟨p₁, _, hp, _, _⟩ | ⟨p₂, _, hp, _, _⟩
        · rcases hq with rfl | rfl
          · exact Regex.Matches.unionL ((hacc₁ w).mp ((hrun_from _ w _ hrest rfl).1 N₁.start rfl))
          · exact Regex.Matches.unionR ((hacc₂ w).mp ((hrun_from _ w _ hrest rfl).2 N₂.start rfl))
        · rcases hp with hp | hp
          · exact absurd hp.symm (hlift₁_ne_s _)
          · exact absurd hp.symm (hlift₂_ne_s _)
        · exact absurd hp.symm (hlift₁_ne_s p₁)
        · exact absurd hp.symm (hlift₂_ne_s p₂)
      | step hc _ =>
        rcases hc with ⟨p₁, _, hp, _, _⟩ | ⟨p₂, _, hp, _, _⟩
        · exact absurd hp.symm (hlift₁_ne_s p₁)
        · exact absurd hp.symm (hlift₂_ne_s p₂)
    · intro hm
      cases hm with
      | unionL hm1 =>
        rw [← List.append_nil w]
        exact ENFA.Run.eps (Or.inl ⟨rfl, Or.inl rfl⟩)
          (ENFA.run_trans N (hrun₁_to _ _ w ((hacc₁ w).mpr hm1))
            (ENFA.Run.eps (Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩)) (ENFA.Run.refl _)))
      | unionR hm2 =>
        rw [← List.append_nil w]
        exact ENFA.Run.eps (Or.inl ⟨rfl, Or.inr rfl⟩)
          (ENFA.run_trans N (hrun₂_to _ _ w ((hacc₂ w).mpr hm2))
            (ENFA.Run.eps (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)) (ENFA.Run.refl _)))
  | concat r₁ r₂ ih₁ ih₂ =>
    obtain ⟨N₁, _, _, _, hacc₁⟩ := ih₁
    obtain ⟨N₂, hna2, hnac2, _, hacc₂⟩ := ih₂
    let n₁ := N₁.numStates
    let n₂ := N₂.numStates
    let total := n₁ + n₂
    let lift₁ (q : Fin n₁) : Fin total := ⟨q.val, by omega⟩
    let lift₂ (q : Fin n₂) : Fin total := ⟨n₁ + q.val, by omega⟩
    let N : ENFA Alpha := {
      numStates := total
      start := lift₁ N₁.start
      accept := lift₂ N₂.accept
      epsStep := fun p q =>
        (p = lift₁ N₁.accept ∧ q = lift₂ N₂.start) ∨
        (∃ p₁ q₁, p = lift₁ p₁ ∧ q = lift₁ q₁ ∧ N₁.epsStep p₁ q₁) ∨
        (∃ p₂ q₂, p = lift₂ p₂ ∧ q = lift₂ q₂ ∧ N₂.epsStep p₂ q₂)
      charStep := fun p c q =>
        (∃ p₁ q₁, p = lift₁ p₁ ∧ q = lift₁ q₁ ∧ N₁.charStep p₁ c q₁) ∨
        (∃ p₂ q₂, p = lift₂ p₂ ∧ q = lift₂ q₂ ∧ N₂.charStep p₂ c q₂)
    }
    have hdisj : ∀ q₁ q₂, lift₁ q₁ ≠ lift₂ q₂ := fun q₁ q₂ h => by
      have := congrArg Fin.val h; simp [lift₁, lift₂] at this; omega
    have hinj₁ : ∀ {p q}, lift₁ p = lift₁ q → p = q := fun h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [lift₁] at this; omega
    have hinj₂ : ∀ {p q}, lift₂ p = lift₂ q → p = q := fun h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [lift₂] at this; omega
    have hrun₁_to : ∀ p q w, N₁.Run p w q → N.Run (lift₁ p) w (lift₁ q) := by
      intro p q w hr
      induction hr with
      | refl _ => exact ENFA.Run.refl _
      | eps he _ ih => exact ENFA.Run.eps (Or.inr (Or.inl ⟨_, _, rfl, rfl, he⟩)) ih
      | step hc _ ih => exact ENFA.Run.step (Or.inl ⟨_, _, rfl, rfl, hc⟩) ih
    have hrun₂_to : ∀ p q w, N₂.Run p w q → N.Run (lift₂ p) w (lift₂ q) := by
      intro p q w hr
      induction hr with
      | refl _ => exact ENFA.Run.refl _
      | eps he _ ih => exact ENFA.Run.eps (Or.inr (Or.inr ⟨_, _, rfl, rfl, he⟩)) ih
      | step hc _ ih => exact ENFA.Run.step (Or.inr ⟨_, _, rfl, rfl, hc⟩) ih
    have hrun_from : ∀ x w y, N.Run x w y → y = lift₂ N₂.accept →
        (∀ p, x = lift₂ p → N₂.Run p w N₂.accept) ∧
        (∀ p, x = lift₁ p → ∃ u v, w = u ++ v ∧ N₁.Run p u N₁.accept ∧ N₂.Run N₂.start v N₂.accept) := by
      intro x w y hr
      induction hr with
      | refl q =>
        intro hy; subst hy
        exact ⟨fun p hp => by have := hinj₂ hp; subst this; exact ENFA.Run.refl _,
               fun p hp => absurd hp.symm (hdisj p _)⟩
      | eps he _ ih =>
        intro hy; subst hy
        constructor
        · intro p hp; subst hp
          rcases he with ⟨hp1, _⟩ | ⟨p₁, _, hp1, _, _⟩ | ⟨p₂, q₂, hp2, rfl, he2⟩
          · exact absurd hp1.symm (hdisj _ p)
          · exact absurd hp1.symm (hdisj p₁ p)
          · have := hinj₂ hp2; subst this; exact ENFA.Run.eps he2 ((ih rfl).1 q₂ rfl)
        · intro p hp; subst hp
          rcases he with ⟨hp1, rfl⟩ | ⟨p₁, q₁, hp1, rfl, he1⟩ | ⟨p₂, _, hp2, _, _⟩
          · have := hinj₁ hp1; subst this
            exact ⟨[], _, rfl, ENFA.Run.refl _, (ih rfl).1 N₂.start rfl⟩
          · have := hinj₁ hp1; subst this
            obtain ⟨u, v, rfl, hu, hv⟩ := (ih rfl).2 q₁ rfl
            exact ⟨u, v, rfl, ENFA.Run.eps he1 hu, hv⟩
          · exact absurd hp2 (hdisj p p₂)
      | step hc _ ih =>
        intro hy; subst hy
        constructor
        · intro p hp; subst hp
          rcases hc with ⟨p₁, _, hp1, _, _⟩ | ⟨p₂, q₂, hp2, rfl, hc2⟩
          · exact absurd hp1.symm (hdisj p₁ p)
          · have := hinj₂ hp2; subst this; exact ENFA.Run.step hc2 ((ih rfl).1 q₂ rfl)
        · intro p hp; subst hp
          rcases hc with ⟨p₁, q₁, hp1, rfl, hc1⟩ | ⟨p₂, _, hp2, _, _⟩
          · have := hinj₁ hp1; subst this
            obtain ⟨u, v, rfl, hu, hv⟩ := (ih rfl).2 q₁ rfl
            exact ⟨_ :: u, v, rfl, ENFA.Run.step hc1 hu, hv⟩
          · exact absurd hp2 (hdisj p p₂)
    refine ⟨N, ?_, ?_, hdisj _ _, ?_⟩
    · intro q he
      rcases he with ⟨hp, _⟩ | ⟨p₁, _, hp, _, _⟩ | ⟨p₂, q₂, hp, _, he2⟩
      · exact hdisj _ _ hp.symm
      · exact hdisj _ _ hp.symm
      · have := hinj₂ hp; subst this; exact hna2 q₂ he2
    · intro q a hc
      rcases hc with ⟨p₁, _, hp, _, _⟩ | ⟨p₂, q₂, hp, _, hc2⟩
      · exact hdisj _ _ hp.symm
      · have := hinj₂ hp; subst this; exact hnac2 q₂ a hc2
    · intro w; constructor
      · intro h
        obtain ⟨u, v, rfl, hu, hv⟩ := (hrun_from _ w _ h rfl).2 N₁.start rfl
        exact Regex.Matches.concat ((hacc₁ u).mp hu) ((hacc₂ v).mp hv)
      · intro hm
        cases hm with
        | concat hm1 hm2 =>
          exact ENFA.run_trans N (hrun₁_to _ _ _ ((hacc₁ _).mpr hm1))
            (ENFA.Run.eps (Or.inl ⟨rfl, rfl⟩) (hrun₂_to _ _ _ ((hacc₂ _).mpr hm2)))
  | star r ih =>
    obtain ⟨N₁, _, _, _, hacc₁⟩ := ih
    let n₁ := N₁.numStates
    let total := 2 + n₁
    let sNew : Fin total := ⟨0, by omega⟩
    let aNew : Fin total := ⟨1, by omega⟩
    let lift (q : Fin n₁) : Fin total := ⟨2 + q.val, by omega⟩
    let N : ENFA Alpha := {
      numStates := total
      start := sNew
      accept := aNew
      epsStep := fun p q =>
        (p = sNew ∧ (q = aNew ∨ q = lift N₁.start)) ∨
        (p = lift N₁.accept ∧ (q = aNew ∨ q = lift N₁.start)) ∨
        (∃ p₁ q₁, p = lift p₁ ∧ q = lift q₁ ∧ N₁.epsStep p₁ q₁)
      charStep := fun p c q =>
        ∃ p₁ q₁, p = lift p₁ ∧ q = lift q₁ ∧ N₁.charStep p₁ c q₁
    }
    have hne_s : ∀ q, lift q ≠ sNew := fun q h => by have := congrArg Fin.val h; simp [lift, sNew] at this
    have hne_a : ∀ q, lift q ≠ aNew := fun q h => by have := congrArg Fin.val h; simp [lift, aNew] at this; omega
    have hinj : ∀ {p q}, lift p = lift q → p = q := fun h => by
      apply Fin.ext; have := congrArg Fin.val h; simp [lift] at this; omega
    have hna : ∀ q, ¬ N.epsStep aNew q := by
      intro q he
      rcases he with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨p₁, _, hp, _, _⟩
      · have := congrArg Fin.val hp; simp [sNew, aNew] at this
      · exact hne_a _ hp.symm
      · exact hne_a p₁ hp.symm
    have hnac : ∀ q a, ¬ N.charStep aNew a q := by
      intro q a hc
      obtain ⟨p₁, _, hp, _, _⟩ := hc
      exact hne_a p₁ hp.symm
    have hrun_to : ∀ p q w, N₁.Run p w q → N.Run (lift p) w (lift q) := by
      intro p q w hr
      induction hr with
      | refl _ => exact ENFA.Run.refl _
      | eps he _ ih => exact ENFA.Run.eps (Or.inr (Or.inr ⟨_, _, rfl, rfl, he⟩)) ih
      | step hc _ ih => exact ENFA.Run.step ⟨_, _, rfl, rfl, hc⟩ ih
    have hrun_from : ∀ x w y, N.Run x w y → y = aNew →
        ∀ p, x = lift p → ∃ u v, w = u ++ v ∧ N₁.Run p u N₁.accept ∧ (Regex.star r).Matches v := by
      intro x w y hr
      induction hr with
      | refl q =>
        intro hy p hp; subst hy; exact absurd hp.symm (hne_a p)
      | eps he hrest ih =>
        intro hy p hp; subst hy; subst hp
        rcases he with ⟨hs, _⟩ | ⟨hacc, hq⟩ | ⟨p₁, q₁, hp1, rfl, he1⟩
        · exact absurd hs (hne_s p)
        · have := hinj hacc; subst this
          rcases hq with rfl | rfl
          · obtain ⟨rfl, _⟩ := ENFA.no_out_run N aNew hna (fun a r => hnac r a) hrest
            exact ⟨[], [], rfl, ENFA.Run.refl _, Regex.Matches.starNil⟩
          · obtain ⟨u, v, rfl, hu, hv⟩ := ih rfl N₁.start rfl
            exact ⟨[], u ++ v, rfl, ENFA.Run.refl _, Regex.Matches.starCons ((hacc₁ u).mp hu) hv⟩
        · have := hinj hp1; subst this
          obtain ⟨u, v, rfl, hu, hv⟩ := ih rfl q₁ rfl
          exact ⟨u, v, rfl, ENFA.Run.eps he1 hu, hv⟩
      | step hc _ ih =>
        intro hy p hp; subst hy; subst hp
        obtain ⟨p₁, q₁, hp1, rfl, hc1⟩ := hc
        have := hinj hp1; subst this
        obtain ⟨u, v, rfl, hu, hv⟩ := ih rfl q₁ rfl
        exact ⟨_ :: u, v, rfl, ENFA.Run.step hc1 hu, hv⟩
    refine ⟨N, hna, hnac, fun h => by have := congrArg Fin.val h; simp [sNew, aNew] at this, ?_⟩
    intro w; constructor
    · intro h
      cases h with
      | eps he hrest =>
        rcases he with ⟨_, hq⟩ | ⟨hp, _⟩ | ⟨p₁, _, hp, _, _⟩
        · rcases hq with rfl | rfl
          · obtain ⟨rfl, _⟩ := ENFA.no_out_run N aNew hna (fun a r => hnac r a) hrest
            exact Regex.Matches.starNil
          · obtain ⟨u, v, rfl, hu, hv⟩ := hrun_from _ _ _ hrest rfl N₁.start rfl
            exact Regex.Matches.starCons ((hacc₁ u).mp hu) hv
        · exact absurd hp.symm (hne_s _)
        · exact absurd hp.symm (hne_s p₁)
      | step hc _ =>
        obtain ⟨p₁, _, hp, _, _⟩ := hc
        exact absurd hp.symm (hne_s p₁)
    · intro hm
      have hloop : ∀ w', (Regex.star r).Matches w' →
          w' = [] ∨ N.Run (lift N₁.start) w' aNew := by
        intro w' hmw
        generalize hreg : Regex.star r = R at hmw
        induction hmw with
        | starNil => exact Or.inl rfl
        | starCons hhead _ _ ihs =>
          injection hreg with hr; subst hr
          right
          have hr1 := hrun_to _ _ _ ((hacc₁ _).mpr hhead)
          rcases ihs rfl with rfl | htail
          · exact ENFA.run_trans N hr1 (ENFA.Run.eps (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) (ENFA.Run.refl _))
          · exact ENFA.run_trans N hr1 (ENFA.Run.eps (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)) htail)
        | _ => cases hreg
      rcases hloop w hm with rfl | hrun
      · exact ENFA.Run.eps (Or.inl ⟨rfl, Or.inl rfl⟩) (ENFA.Run.refl _)
      · exact ENFA.Run.eps (Or.inl ⟨rfl, Or.inr rfl⟩) hrun

#print axioms kleeneRegex_iff
#print axioms kleene_dfa_to_regex
#print axioms kleene_regex_to_enfa

end ComplexityTheory.KleenesTheorem
