import KiwiLean.R411.NearInterpolation
import KiwiLean.R411.CentralTheorem
import KiwiLean.R411.OrderComparison

/-! # The two near-region bounds on the Chebyshev grid

Use the equation at zero to identify the reciprocal sum. Then take
the better entry of (10) for each range. In both cases the comparison
is uniform in the first node, given the cutoff from (5).
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open NearLarge Real

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {Y : ℝ → ℝ} {t : ℝ}

structure NearData (n k : ℕ) (u : Fin (n-k-1) → ℝ) (i : Fin (n-k-1))
    (Y : ℝ → ℝ) (t : ℝ) : Prop where
  lower : 0 < t
  near : t < u i
  least : ∀ j, u i ≤ u j
  upper : ∀ j, u j ≤ 2*scale n k
  mean : ∑ j, u j = ((n-k-1:ℕ):ℝ)*scale n k
  equation : Central.Equation u k (scale n k) ((2*(k:ℝ)+3)*Central.beta n k) 0
  stationary : HasDerivAt Y 0 t
  expansion : Nonempty (Interpolation u k (scale n k) (n-k:ℕ) t Y)

variable {i : Fin (n-k-1)}

theorem NearData.before_mean (D : NearData n k u i Y t) : t < scale n k := by
  have sm : ∑ _j : Fin (n-k-1), t < ∑ j, u j :=
    Finset.sum_lt_sum_of_nonempty ⟨i,Finset.mem_univ _⟩
      fun j _ => D.near.trans_le (D.least j)
  rw [D.mean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sm
  exact lt_of_mul_lt_mul_left sm (by positivity)

theorem NearData.reciprocal (D : NearData n k u i Y t) :
    psi u 0 = Central.beta n k := by
  have z (j) := (D.lower.trans D.near).trans_le (D.least j)
  have h := (derivative le_rfl z).deriv
  have e : deriv (Q u) 0 = -Central.beta n k :=
    Central.derivative_zero (by positivity) D.equation
  have one : Q u 0 = 1 := by simp [Q]
  rw [one,mul_one,e] at h
  exact neg_injective h.symm

private theorem NearData.both (D : NearData n k u i Y t) (hr : 4 ≤ n-k)
    {d : ℝ} (hd : 0 ≤ d) (low : scale n k * d ≤ t) :
    |Y t| ≤ 2/(2*(k:ℝ)+1) * exp (-(Central.beta n k-1/u i)*(scale n k*d)) +
      min ((1+d)/(1-d)*exp (-Central.beta n k*(scale n k*d)) /
        (((n-k:ℕ):ℝ)*Central.beta n k))
        (scale n k*(1+d)*(1-d)^(n-k-1) / (((n-k:ℕ):ℝ)*(((n-k:ℕ):ℝ)-1))) := by
  obtain ⟨F⟩ := D.expansion
  have hb := D.before_mean
  have bp := D.lower.trans hb
  have q := F.near_bound i D.least D.mean (by omega) (by positivity)
    (by exact_mod_cast (show 0 < n-k by omega)) (mul_nonneg bp.le hd) low D.lower hb
    (fun j => D.near.trans_le (D.least j)) D.upper D.stationary
  have plus : scale n k + scale n k*d = scale n k*(1+d) := by ring
  have minus : scale n k - scale n k*d = scale n k*(1-d) := by ring
  rw [D.reciprocal,plus,minus,mul_div_mul_left _ _ bp.ne',mul_div_cancel_left₀ _ bp.ne',
    Nat.cast_sub (show 1 ≤ n-k by omega), Nat.cast_one] at q
  exact q

theorem NearData.middle (D : NearData n k u i Y t) (hr : 4 ≤ n-k)
    (low : NearMiddle.t₀ n k ≤ t) : |Y t| ≤ NearMiddle.near n k (u i) :=
  (D.both hr (d := NearMiddle.d n k) (by unfold NearMiddle.d; positivity) low).trans
    (add_le_add le_rfl (min_le_left _ _))

theorem NearData.large (D : NearData n k u i Y t) (hr : 4 ≤ n-k)
    (low : scale n k * cutoff n k ≤ t) :
    |Y t| ≤ nodalTerm n k (u i) + residualTerm n k :=
  (D.both hr (d := cutoff n k) (by unfold cutoff; positivity) low).trans
    (add_le_add le_rfl (min_le_right _ _))

#print axioms NearData.middle
#print axioms NearData.large
end KiwiLean.R411.Nodes
