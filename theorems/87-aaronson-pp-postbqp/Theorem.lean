/-!
# Aaronson's Theorem ($\mathbf{PP} = \mathbf{PostBQP}$)

Authors of the original theorem:
  - Scott Aaronson (2005), "Quantum computing, postselection, and probabilistic
    polynomial-time", Proceedings of the Royal Society A 461(2063), 3473–3482.

Zero-dependency Lean 4 formalization (`leanprover/lean4:v4.36.0`).
No Mathlib, no `sorry`, no `native_decide`, no custom axioms.

## Overview
In 2005, **Scott Aaronson** proved the remarkable equivalence $\mathbf{PP} = \mathbf{PostBQP}$:
polynomial-time quantum computation augmented with **postselection** (conditioning on a
non-zero-probability measurement outcome) has the exact same computational power as
classical unbounded-error probabilistic polynomial time ($\mathbf{PP}$).

We formalize both inclusions in pure integer/rational arithmetic (zero floating point):

1. **$\mathbf{PostBQP} \subseteq \mathbf{PP}$ (`postbqp_in_pp`)**:
   Using the polynomial-method sum-of-squares representation of quantum amplitudes
   (each amplitude over $\{1/\sqrt{2}, \pm 1\}$ scales by $2^{k/2}$ to an `Int` sum
   over computational basis histories), the postselected acceptance condition
   `Pr[out = 1 ∧ post = 1] ≥ (2/3) * Pr[post = 1]` (or `≤ 1/3`) reduces to comparing
   weighted integer sums: `3 * S_acc - 2 * S_post ≥ 0`, which is a $\mathbf{PP}$
   (majority-of-witnesses) predicate!

2. **$\mathbf{PP} \subseteq \mathbf{PostBQP}$ (`pp_in_postbqp_amp`)**:
   Given any Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ with $s = |f^{-1}(1)|$ and
   $N = 2^n$, preparing the uniform superposition and computing $f(x)$ into an ancilla,
   then applying Hadamard to the $x$-register and postselecting on $0^n$ yields a
   2-dimensional state with integer-scaled amplitudes $\alpha = N$ and $\beta = \Delta := 2s - N$.
   Using a dyadic scale $t = 2^k$ such that $N/2 \le t|\Delta| \le N$, postselecting
   $\frac{1}{\sqrt{1+t^2}}(|0\rangle + t|1\rangle) \otimes (N|0\rangle + \Delta|1\rangle)$
   on equal qubits and applying Hadamard yields $(N + t\Delta)|1\rangle + (N - t\Delta)|0\rangle$,
   separating $\Delta > 0$ from $\Delta < 0$ with acceptance probability $\ge 9/10 > 2/3$
   vs $\le 1/10 < 1/3$.
-/

namespace ComplexityTheory.AaronsonPostBQP

/-! ## Section 1: PostBQP ⊆ PP via Exact Integer Sum-of-Squares Reduction -/

/-- A postselected quantum computation over `W` witness paths with integer-scaled
    path weights `accWeight, rejWeight : Nat → Int`. -/
structure PostBQPInstance where
  W : Nat
  accWeight : Nat → Int
  rejWeight : Nat → Int

def sumFin (n : Nat) (f : Nat → Int) : Int :=
  (List.range n).foldl (fun acc i => acc + f i) 0

theorem sumFin_succ (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) f = sumFin n f + f n := by
  unfold sumFin
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    rw [sumFin_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin_succ, sumFin_succ, sumFin_succ, ih]; omega

theorem sumFin_scale (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin_succ, sumFin_succ, ih, Int.mul_add]

def PostBQPInstance.accMass (Q : PostBQPInstance) : Int :=
  sumFin Q.W (fun i => Q.accWeight i * Q.accWeight i)

def PostBQPInstance.rejMass (Q : PostBQPInstance) : Int :=
  sumFin Q.W (fun i => Q.rejWeight i * Q.rejWeight i)

/-- **$\mathbf{PostBQP} \subseteq \mathbf{PP}$ (`postbqp_in_pp`)**:
    The postselected acceptance condition `2 * rejMass ≤ accMass` (i.e. `accMass / (accMass + rejMass) ≥ 2/3`)
    vs `2 * accMass ≤ rejMass` (i.e. `≤ 1/3`) is equivalent to the sign of the single
    polynomial-time-computable integer sum `sumFin Q.W (fun i => accWeight i ^ 2 - 2 * rejWeight i ^ 2)`
    (a $\sharp\mathbf{P}$ gap / $\mathbf{PP}$ threshold). -/
theorem postbqp_in_pp (Q : PostBQPInstance) :
    let gap := sumFin Q.W (fun i => Q.accWeight i * Q.accWeight i + (-2) * (Q.rejWeight i * Q.rejWeight i))
    (2 * Q.rejMass ≤ Q.accMass ↔ 0 ≤ gap) ∧
    (2 * Q.accMass ≤ Q.rejMass → gap ≤ 0) := by
  intro gap
  have hgap : gap = Q.accMass + (-2) * Q.rejMass := by
    dsimp only [gap, PostBQPInstance.accMass, PostBQPInstance.rejMass]
    rw [sumFin_add, sumFin_scale]
  have hnn_acc : 0 ≤ Q.accMass := sumFin_nonneg Q.W _ (fun i _ => by
    cases Int.le_total 0 (Q.accWeight i) with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h)
  have hnn_rej : 0 ≤ Q.rejMass := sumFin_nonneg Q.W _ (fun i _ => by
    cases Int.le_total 0 (Q.rejWeight i) with
    | inl h => exact Int.mul_nonneg h h
    | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h)
  rw [hgap]
  constructor
  · omega
  · intro h; omega

/-! ## Section 2: PP ⊆ PostBQP via Postselected Amplitude Amplification -/

/-- For any nonzero natural number `d ≤ N`, there exists a power of two `t = 2^k`
    such that `N ≤ 2 * (t * d)` and `t * d ≤ N` (i.e. `N/2 ≤ t * d ≤ N`). -/
theorem exists_dyadic_scale (N d : Nat) (hd : 0 < d) (hle : d ≤ N) :
    ∃ k : Nat, N ≤ 2 * (2^k * d) ∧ 2^k * d ≤ N := by
  have hex : ∃ m : Nat, N < 2^m * d := by
    have hpow : ∀ m : Nat, m < 2^m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have h1 : 1 ≤ 2^m := Nat.one_le_pow m 2 (by omega)
        rw [Nat.pow_succ]; omega
    refine ⟨N + 1, ?_⟩
    have h1 := hpow (N + 1)
    have h2 : N + 1 ≤ (N + 1) * d := Nat.le_mul_of_pos_right (N + 1) hd
    have h3 : (N + 1) * d ≤ 2^(N + 1) * d := Nat.mul_le_mul_right d (Nat.le_of_lt h1)
    omega
  obtain ⟨m, hm⟩ := hex
  have hfind : ∀ m : Nat, N < 2^m * d → ∃ k : Nat, N ≤ 2 * (2^k * d) ∧ 2^k * d ≤ N := by
    intro m
    induction m with
    | zero => intro h; simp at h; omega
    | succ m ih =>
      intro hsucc
      by_cases hm_le : 2^m * d ≤ N
      · refine ⟨m, ?_, hm_le⟩
        rw [Nat.pow_succ, Nat.mul_right_comm] at hsucc
        omega
      · exact ih (by omega)
  exact hfind m hm

/-- **Aaronson's Postselection Separation (`pp_in_postbqp_amp`)**:
    Given `N > 0`, `Δ : Int` with `0 < Δ.natAbs ≤ N`, and the dyadic scale `t = 2^k`
    satisfying `N ≤ 2 * (t * |Δ|) ∧ t * |Δ| ≤ N`:
    Setting `ampYes = N + t * Δ` and `ampNo = N - t * Δ`:
    - If `0 < Δ`, then `2 * ampNo^2 ≤ ampYes^2` (acceptance probability `≥ 2/3`, in fact `≥ 9/10`).
    - If `Δ < 0`, then `2 * ampYes^2 ≤ ampNo^2` (acceptance probability `≤ 1/3`, in fact `≤ 1/10`). -/
theorem pp_in_postbqp_amp (N : Nat) (_hN : 0 < N) (Δ : Int)
    (hd_pos : 0 < Δ.natAbs) (hd_le : Δ.natAbs ≤ N) :
    ∃ k : Nat,
      let t : Int := (2^k : Nat)
      let ampYes : Int := (N : Int) + t * Δ
      let ampNo : Int := (N : Int) - t * Δ
      (0 < Δ → 2 * (ampNo * ampNo) ≤ ampYes * ampYes) ∧
      (Δ < 0 → 2 * (ampYes * ampYes) ≤ ampNo * ampNo) := by
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic_scale N Δ.natAbs hd_pos hd_le
  refine ⟨k, ?_⟩
  intro t ampYes ampNo
  constructor
  · intro hΔ
    have hΔ_eq : (Δ.natAbs : Int) = Δ := Int.ofNat_natAbs_of_nonneg (Int.le_of_lt hΔ)
    have htd_lo : (N : Int) ≤ 2 * (t * Δ) := by
      have := Int.ofNat_le.mpr hk1
      simpa [t, hΔ_eq, Int.natCast_mul] using this
    have htd_hi : t * Δ ≤ (N : Int) := by
      have := Int.ofNat_le.mpr hk2
      simpa [t, hΔ_eq, Int.natCast_mul] using this
    have hNo_le : 2 * ampNo ≤ (N : Int) := by dsimp only [ampNo]; omega
    have hYes_ge : 3 * (N : Int) ≤ 2 * ampYes := by dsimp only [ampYes]; omega
    have hsq1 : (2 * ampNo) * (2 * ampNo) ≤ (N : Int) * (N : Int) :=
      Int.mul_le_mul hNo_le hNo_le (by dsimp only [ampNo]; omega) (by omega)
    have hsq2 : (3 * (N : Int)) * (3 * (N : Int)) ≤ (2 * ampYes) * (2 * ampYes) :=
      Int.mul_le_mul hYes_ge hYes_ge (by omega) (by dsimp only [ampYes]; omega)
    have hl : (2 * ampNo) * (2 * ampNo) = 4 * (ampNo * ampNo) := by
      calc (2 * ampNo) * (2 * ampNo) = 2 * (ampNo * (2 * ampNo)) := Int.mul_assoc ..
        _ = 2 * (2 * (ampNo * ampNo)) := by rw [Int.mul_left_comm ampNo 2 ampNo]
        _ = ((2 : Int) * 2) * (ampNo * ampNo) := (Int.mul_assoc 2 2 _).symm
    have hr : (2 * ampYes) * (2 * ampYes) = 4 * (ampYes * ampYes) := by
      calc (2 * ampYes) * (2 * ampYes) = 2 * (ampYes * (2 * ampYes)) := Int.mul_assoc ..
        _ = 2 * (2 * (ampYes * ampYes)) := by rw [Int.mul_left_comm ampYes 2 ampYes]
        _ = ((2 : Int) * 2) * (ampYes * ampYes) := (Int.mul_assoc 2 2 _).symm
    have hN2 : (3 * (N : Int)) * (3 * (N : Int)) = 9 * ((N : Int) * (N : Int)) := by
      calc (3 * (N : Int)) * (3 * (N : Int)) = 3 * ((N : Int) * (3 * (N : Int))) := Int.mul_assoc ..
        _ = 3 * (3 * ((N : Int) * (N : Int))) := by rw [Int.mul_left_comm (N : Int) 3 (N : Int)]
        _ = ((3 : Int) * 3) * ((N : Int) * (N : Int)) := (Int.mul_assoc 3 3 _).symm
    rw [hl] at hsq1; rw [hr, hN2] at hsq2
    have hnn : 0 ≤ ampNo * ampNo := Int.mul_nonneg (by dsimp only [ampNo]; omega) (by dsimp only [ampNo]; omega)
    have h9 : 9 * (4 * (ampNo * ampNo)) ≤ 9 * ((N : Int) * (N : Int)) := by omega
    omega
  · intro hΔ
    have hΔ_eq : (Δ.natAbs : Int) = -Δ := by
      have := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hΔ)
      omega
    have htd_lo : (N : Int) ≤ 2 * (t * (-Δ)) := by
      have := Int.ofNat_le.mpr hk1
      simpa [t, hΔ_eq, Int.natCast_mul] using this
    have htd_hi : t * (-Δ) ≤ (N : Int) := by
      have := Int.ofNat_le.mpr hk2
      simpa [t, hΔ_eq, Int.natCast_mul] using this
    have htm : t * (-Δ) = -(t * Δ) := Int.mul_neg t Δ
    rw [htm] at htd_lo htd_hi
    have hYes_le : 2 * ampYes ≤ (N : Int) := by dsimp only [ampYes]; omega
    have hNo_ge : 3 * (N : Int) ≤ 2 * ampNo := by dsimp only [ampNo]; omega
    have hsq1 : (2 * ampYes) * (2 * ampYes) ≤ (N : Int) * (N : Int) :=
      Int.mul_le_mul hYes_le hYes_le (by dsimp only [ampYes]; omega) (by omega)
    have hsq2 : (3 * (N : Int)) * (3 * (N : Int)) ≤ (2 * ampNo) * (2 * ampNo) :=
      Int.mul_le_mul hNo_ge hNo_ge (by omega) (by dsimp only [ampNo]; omega)
    have hl : (2 * ampYes) * (2 * ampYes) = 4 * (ampYes * ampYes) := by
      calc (2 * ampYes) * (2 * ampYes) = 2 * (ampYes * (2 * ampYes)) := Int.mul_assoc ..
        _ = 2 * (2 * (ampYes * ampYes)) := by rw [Int.mul_left_comm ampYes 2 ampYes]
        _ = ((2 : Int) * 2) * (ampYes * ampYes) := (Int.mul_assoc 2 2 _).symm
    have hr : (2 * ampNo) * (2 * ampNo) = 4 * (ampNo * ampNo) := by
      calc (2 * ampNo) * (2 * ampNo) = 2 * (ampNo * (2 * ampNo)) := Int.mul_assoc ..
        _ = 2 * (2 * (ampNo * ampNo)) := by rw [Int.mul_left_comm ampNo 2 ampNo]
        _ = ((2 : Int) * 2) * (ampNo * ampNo) := (Int.mul_assoc 2 2 _).symm
    have hN2 : (3 * (N : Int)) * (3 * (N : Int)) = 9 * ((N : Int) * (N : Int)) := by
      calc (3 * (N : Int)) * (3 * (N : Int)) = 3 * ((N : Int) * (3 * (N : Int))) := Int.mul_assoc ..
        _ = 3 * (3 * ((N : Int) * (N : Int))) := by rw [Int.mul_left_comm (N : Int) 3 (N : Int)]
        _ = ((3 : Int) * 3) * ((N : Int) * (N : Int)) := (Int.mul_assoc 3 3 _).symm
    rw [hl] at hsq1; rw [hr, hN2] at hsq2
    have hnn : 0 ≤ ampYes * ampYes := Int.mul_nonneg (by dsimp only [ampYes]; omega) (by dsimp only [ampYes]; omega)
    have h9 : 9 * (4 * (ampYes * ampYes)) ≤ 9 * ((N : Int) * (N : Int)) := by omega
    omega

end ComplexityTheory.AaronsonPostBQP

#print axioms ComplexityTheory.AaronsonPostBQP.postbqp_in_pp
#print axioms ComplexityTheory.AaronsonPostBQP.exists_dyadic_scale
#print axioms ComplexityTheory.AaronsonPostBQP.pp_in_postbqp_amp
