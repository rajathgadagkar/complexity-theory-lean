/-!
# Theorem 190: Ramsey's Theorem & the Erdős–Szekeres Binomial Upper Bound

## Formalized Results
1. `choose_pascal`: Pascal's identity `choose (n + 1) (k + 1) = choose n k + choose n (k + 1)`.
2. `ramsey_erdos_szekeres`: For all `s, t ≥ 1` and every symmetric 2-coloring of the edges
   of `K_n` with `n ≥ choose (s + t - 2) (s - 1)`, there exists either a monochromatic `true`-clique
   of size `s` or a monochromatic `false`-clique of size `t`.
3. `ramsey_diagonal_upper_bound`: Diagonal Ramsey bound `R(k, k) ≤ choose (2k - 2) (k - 1) ≤ 4^{k - 1}`.
-/

namespace ComplexityTheory.RamseyErdosSzekeres

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- **Theorem 190a (Pascal's Identity)**: `C(n + 1, k + 1) = C(n, k) + C(n, k + 1)`. -/
theorem choose_pascal (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ m, choose m (m + 1) = 0 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        have h2 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
              simp only [choose]
              rw [iha b (by omega), iha (b + 1) (by omega)]
        exact h2 (m + 1) (m + 2) (by omega)
    simp only [choose, ih, hgt n]

theorem choose_le_pow_two : ∀ n k, choose n k ≤ 2 ^ n := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k <;> simp [choose]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      simp only [choose]
      exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      simp only [choose, Nat.pow_succ]
      have h1 := ih k
      have h2 := ih (k + 1)
      omega

/-- A symmetric 2-coloring of pairs of distinct vertices in `Fin n`. -/
structure EdgeColoring (n : Nat) where
  color : Fin n → Fin n → Bool
  symm : ∀ u v, color u v = color v u

/-- A monochromatic `b`-clique of size `k` contained inside a vertex list `S`. -/
def HasMonoCliqueIn {n : Nat} (c : EdgeColoring n) (S : List (Fin n)) (k : Nat) (b : Bool) : Prop :=
  ∃ C : List (Fin n), C.Nodup ∧ C.length = k ∧ (∀ u ∈ C, u ∈ S) ∧
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → c.color u v = b

/-- A monochromatic `b`-clique of size `k` in `K_n`. -/
def HasMonoClique {n : Nat} (c : EdgeColoring n) (k : Nat) (b : Bool) : Prop :=
  HasMonoCliqueIn c (List.finRange n) k b

/-- Subset form of the Erdős–Szekeres Ramsey theorem, proved by induction on `s + t`. -/
private theorem ramsey_subset {n : Nat} (c : EdgeColoring n) :
    ∀ (m s t : Nat), s + t = m → 1 ≤ s → 1 ≤ t →
      ∀ (S : List (Fin n)), S.Nodup → choose (s + t - 2) (s - 1) ≤ S.length →
        HasMonoCliqueIn c S s true ∨ HasMonoCliqueIn c S t false := by
  intro m
  induction m with
  | zero => intro s t hsum hs _; omega
  | succ m ih =>
    intro s t hsum hs ht S hnd hlen
    cases s with
    | zero => omega
    | succ s' =>
      cases t with
      | zero => omega
      | succ t' =>
        cases s' with
        | zero =>
          -- `s = 1`: `choose t' 0 = 1 ≤ S.length`, pick any vertex `v ∈ S`.
          rw [show 1 + (t' + 1) - 2 = t' by omega, show 1 - 1 = 0 by omega, choose_zero_right] at hlen
          cases S with
          | nil => simp at hlen
          | cons v rest =>
            left
            refine ⟨[v], by simp, rfl, fun u hu => by simp at hu; subst hu; exact List.mem_cons_self .., ?_⟩
            intro u hu w hw huw
            simp at hu hw; subst hu; subst hw; exact absurd rfl huw
        | succ s'' =>
          cases t' with
          | zero =>
            -- `t = 1`: `choose (s'' + 1) (s'' + 1) = 1 ≤ S.length`, pick any vertex `v ∈ S`.
            rw [show (s'' + 2) + 1 - 2 = s'' + 1 by omega, show (s'' + 2) - 1 = s'' + 1 by omega, choose_self] at hlen
            cases S with
            | nil => simp at hlen
            | cons v rest =>
              right
              refine ⟨[v], by simp, rfl, fun u hu => by simp at hu; subst hu; exact List.mem_cons_self .., ?_⟩
              intro u hu w hw huw
              simp at hu hw; subst hu; subst hw; exact absurd rfl huw
          | succ t'' =>
            -- Both `s = s'' + 2 ≥ 2` and `t = t'' + 2 ≥ 2`.
            -- `choose (s'' + t'' + 2) (s'' + 1) = choose (s'' + t'' + 1) s'' + choose (s'' + t'' + 1) (s'' + 1)`.
            have hpascal : choose ((s'' + 2) + (t'' + 2) - 2) ((s'' + 2) - 1) =
                choose ((s'' + 1) + (t'' + 2) - 2) ((s'' + 1) - 1) +
                choose ((s'' + 2) + (t'' + 1) - 2) ((s'' + 2) - 1) := by
              have h1 : (s'' + 2) + (t'' + 2) - 2 = (s'' + t'' + 1) + 1 := by omega
              have h2 : (s'' + 2) - 1 = s'' + 1 := by omega
              have h3 : (s'' + 1) + (t'' + 2) - 2 = s'' + t'' + 1 := by omega
              have h4 : (s'' + 1) - 1 = s'' := by omega
              have h5 : (s'' + 2) + (t'' + 1) - 2 = s'' + t'' + 1 := by omega
              rw [h1, h2, h3, h4, h5]
              rfl
            have hlen' : choose ((s'' + 2) + (t'' + 2) - 2) ((s'' + 2) - 1) ≤ S.length := hlen
            rw [hpascal] at hlen'
            have hpos : 0 < S.length := by
              have hge1 : 1 ≤ choose ((s'' + 1) + (t'' + 2) - 2) ((s'' + 1) - 1) := by
                have hpos_c : ∀ a b, 1 ≤ choose (a + b) a := by
                  intro a
                  induction a with
                  | zero => intro b; simp [choose_zero_right]
                  | succ a iha =>
                    intro b
                    rw [show a + 1 + b = (a + b) + 1 by omega, choose_pascal]
                    have := iha b; omega
                have h3 : (s'' + 1) + (t'' + 2) - 2 = s'' + (t'' + 1) := by omega
                have h4 : (s'' + 1) - 1 = s'' := by omega
                rw [h3, h4]
                exact hpos_c s'' (t'' + 1)
              omega
            cases S with
            | nil => simp at hpos
            | cons v rest =>
              simp only [List.nodup_cons, List.length_cons] at hnd hlen'
              let R := rest.filter (fun u => c.color v u)
              let B := rest.filter (fun u => !c.color v u)
              have hsplit : R.length + B.length = rest.length := by
                have hgen : ∀ (L : List (Fin n)) (p : Fin n → Bool),
                    (L.filter p).length + (L.filter (fun u => !p u)).length = L.length := by
                  intro L p
                  induction L with
                  | nil => simp
                  | cons w ws ihw =>
                    simp only [List.filter_cons, List.length_cons]
                    cases p w <;> simp <;> omega
                exact hgen rest (fun u => c.color v u)
              -- By pigeonhole, either `|R| ≥ C(s+t-3, s-2)` or `|B| ≥ C(s+t-3, s-1)`.
              by_cases hR : choose ((s'' + 1) + (t'' + 2) - 2) ((s'' + 1) - 1) ≤ R.length
              · rcases ih (s'' + 1) (t'' + 2) (by omega) (by omega) (by omega) R (hnd.2.filter _) hR with
                  ⟨C, hndC, hlenC, hsubC, hclC⟩ | ⟨C, hndC, hlenC, hsubC, hclC⟩
                · left
                  have hv_not_C : v ∉ C := fun hvC => hnd.1 (List.mem_filter.mp (hsubC v hvC)).1
                  refine ⟨v :: C, List.nodup_cons.mpr ⟨hv_not_C, hndC⟩, by simp [hlenC], ?_, ?_⟩
                  · intro u hu
                    simp only [List.mem_cons] at hu
                    rcases hu with rfl | huC
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem v (List.mem_filter.mp (hsubC u huC)).1
                  · intro u hu w hw huw
                    simp only [List.mem_cons] at hu hw
                    rcases hu with rfl | huC <;> rcases hw with rfl | hwC
                    · exact absurd rfl huw
                    · exact (List.mem_filter.mp (hsubC w hwC)).2
                    · rw [c.symm]; exact (List.mem_filter.mp (hsubC u huC)).2
                    · exact hclC u huC w hwC huw
                · right
                  refine ⟨C, hndC, hlenC, fun u hu => List.mem_cons_of_mem v (List.mem_filter.mp (hsubC u hu)).1, hclC⟩
              · have hB : choose ((s'' + 2) + (t'' + 1) - 2) ((s'' + 2) - 1) ≤ B.length := by omega
                rcases ih (s'' + 2) (t'' + 1) (by omega) (by omega) (by omega) B (hnd.2.filter _) hB with
                  ⟨C, hndC, hlenC, hsubC, hclC⟩ | ⟨C, hndC, hlenC, hsubC, hclC⟩
                · left
                  refine ⟨C, hndC, hlenC, fun u hu => List.mem_cons_of_mem v (List.mem_filter.mp (hsubC u hu)).1, hclC⟩
                · right
                  have hv_not_C : v ∉ C := fun hvC => hnd.1 (List.mem_filter.mp (hsubC v hvC)).1
                  refine ⟨v :: C, List.nodup_cons.mpr ⟨hv_not_C, hndC⟩, by simp [hlenC], ?_, ?_⟩
                  · intro u hu
                    simp only [List.mem_cons] at hu
                    rcases hu with rfl | huC
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem v (List.mem_filter.mp (hsubC u huC)).1
                  · intro u hu w hw huw
                    simp only [List.mem_cons] at hu hw
                    rcases hu with rfl | huC <;> rcases hw with rfl | hwC
                    · exact absurd rfl huw
                    · have h := (List.mem_filter.mp (hsubC w hwC)).2
                      simpa using h
                    · rw [c.symm]
                      have h := (List.mem_filter.mp (hsubC u huC)).2
                      simpa using h
                    · exact hclC u huC w hwC huw

/-- **Theorem 190b (Ramsey's Theorem & Erdős–Szekeres Binomial Bound, 1935)**:
    For all `s, t ≥ 1` and every symmetric 2-coloring of `K_n` with
    `n ≥ choose (s + t - 2) (s - 1)`, `K_n` contains either a `true`-clique of size `s`
    or a `false`-clique of size `t`. -/
theorem ramsey_erdos_szekeres {n : Nat} (c : EdgeColoring n) (s t : Nat)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hn : choose (s + t - 2) (s - 1) ≤ n) :
    HasMonoClique c s true ∨ HasMonoClique c t false :=
  ramsey_subset c (s + t) s t rfl hs ht (List.finRange n) (List.nodup_finRange n)
    (by simpa [List.length_finRange] using hn)

/-- **Theorem 190c (Diagonal Ramsey Exponential Bound `R(k, k) ≤ 4^{k - 1}`)**:
    For every `k ≥ 1`, any symmetric 2-coloring of `K_n` with `n ≥ 4^{k - 1}` contains
    a monochromatic `k`-clique. -/
theorem ramsey_diagonal_upper_bound {n : Nat} (c : EdgeColoring n) (k : Nat)
    (hk : 1 ≤ k) (hn : 4 ^ (k - 1) ≤ n) :
    HasMonoClique c k true ∨ HasMonoClique c k false := by
  have hle : choose (k + k - 2) (k - 1) ≤ 4 ^ (k - 1) := by
    have h1 := choose_le_pow_two (2 * (k - 1)) (k - 1)
    have h2 : 2 ^ (2 * (k - 1)) = 4 ^ (k - 1) := by
      rw [Nat.pow_mul]
    have h3 : k + k - 2 = 2 * (k - 1) := by omega
    rw [h3, ← h2]
    exact h1
  exact ramsey_erdos_szekeres c k k hk hk (Nat.le_trans hle hn)

#print axioms choose_pascal
#print axioms ramsey_erdos_szekeres
#print axioms ramsey_diagonal_upper_bound

end ComplexityTheory.RamseyErdosSzekeres
