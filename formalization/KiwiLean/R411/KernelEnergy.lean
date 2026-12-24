import KiwiLean.R411.KernelDerivatives

/-! # The initial energy of the resolvent filter

A finite identity for the rational jets allows the first-test norm
bounds to be proved by a real-variable energy argument.
-/

namespace KiwiLean.R411

open Finset

variable {n : ℕ}

private theorem cos_grid_pos {j : ℕ} (hj : j < n) : 0 < Real.cos (ang n j) := by
  have hn : 0 < n := by omega
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have h : 0 ≤ ang n j := by unfold ang; positivity
    linarith [Real.pi_pos]
  · rw [← ang_self hn]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hj : (j : ℝ) < n)
      (by positivity : 0 < Real.pi / (2 * (n : ℝ)))

private theorem angle_flip (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    ang n (n-j) = Real.pi/2 - ang n j := by
  rw [← ang_self hn]
  simp only [ang, Nat.cast_sub hj]
  ring

theorem coeff_reflect (hn : 0 < n) {j : ℕ} (hj : j ≤ n) :
    coeff n (n-j) = coeff n j := by
  induction j with
  | zero => simp [coeff_self hn]
  | succ j ih =>
    have he := coeff_step (n := n) (i := n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega, ih (by omega), angle_flip hn (by omega),
      angle_flip hn hj, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      ← coeff_step (show j < n by omega)] at he
    have hs : 0 < Real.sin (ang n (j+1)) := by
      rw [← Real.cos_pi_div_two_sub, ← angle_flip hn hj]
      exact cos_grid_pos (by omega)
    exact mul_right_cancel₀ hs.ne' he.symm

private theorem last_numCoeff (hn : 0 < n) {j : ℕ} (hj : j < n) :
    numCoeff n (n-1) j = coeff n (j+1) := by
  have ha : ang n (n-1) - ang n j = Real.pi/2 - ang n (j+1) := by
    rw [angle_flip hn (by omega)]
    simp only [ang, Nat.cast_add, Nat.cast_one]
    ring
  have hb : coeff n (n-1) * Real.cos (ang n (n-1)) = 1 := by
    have h := coeff_step (n := n) (i := n-1) (by omega)
    rw [Nat.sub_add_cancel hn, coeff_self hn, ang_self hn, Real.sin_pi_div_two, one_mul] at h
    exact h.symm
  have hs : 0 < Real.sin (ang n (j+1)) := by
    rw [← Real.cos_pi_div_two_sub, ← angle_flip hn (by omega)]
    exact cos_grid_pos (by omega)
  rw [numCoeff, kernel, ha, Real.cos_pi_div_two_sub, ← mul_div_assoc]
  apply (div_eq_iff hs.ne').mpr
  rw [coeff_step hj]
  linear_combination coeff n j * Real.cos (ang n j) * hb

theorem laplaceJet_last (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    z * laplaceJet n z (n-1) = 1 - 1 / denom n z := by
  apply mul_right_cancel₀ (denom_pos hz.le).ne'
  rw [mul_assoc, laplaceJet_mul_denom (by omega) hz.le, sub_mul, one_mul,
    div_mul_cancel₀ _ (denom_pos hz.le).ne', numer, denom, sum_range_succ, sum_range_succ']
  rw [show numCoeff n (n-1) n = 0 by simp [numCoeff, hn], zero_mul, add_zero,
    coeff_zero, pow_zero, one_mul, add_sub_cancel_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [last_numCoeff hn (mem_range.mp hj), pow_succ]
  ring

/-- Twice the scale times the initial energy equals
`1 - (1 + z^(2n)) / p(z)^2`. -/
theorem initial_energy (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    2 * z * (∑ j ∈ range n, (z^j / denom n z) * laplaceJet n z (n-1-j)) =
      1 - (1 + (z^n)^2) / (denom n z)^2 := by
  let U := laplaceJet n z
  let p := denom n z
  let a := fun j : ℕ => z^j * U (n-1-j)
  have he : z * (∑ j ∈ range n, a j) + z * (∑ j ∈ range n, a j) =
      p - (1 + (z^n)^2) / p := by
    have h1 : (∑ j ∈ range n, a j) = (∑ j ∈ range (n-1), a (j+1)) + a 0 := by
      rw [← sum_range_succ', Nat.sub_add_cancel hn]
    have h2 : (∑ j ∈ range n, a j) = (∑ j ∈ range (n-1), a j) + a (n-1) := by
      rw [← sum_range_succ, Nat.sub_add_cancel hn]
    have hs : (∑ j ∈ range (n-1), (z * a (j+1) + z * a j)) =
        ∑ j ∈ range (n-1), coeff n (j+1) * z^(j+1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      unfold a U
      rw [show n-1-j = n-1-(j+1)+1 by omega, laplaceJet,
        show n-1-(j+1)+1 = n-(j+1) by omega, coeff_reflect hn (by omega)]
      ring
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have hp : p = (∑ j ∈ range (n-1), coeff n (j+1) * z^(j+1)) + z^n + 1 := by
      unfold p denom
      rw [sum_range_succ', coeff_zero, pow_zero, one_mul]
      congr 1
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hn]
      rw [sum_range_succ, Nat.sub_add_cancel hn, coeff_self hn, one_mul]
    have h0 : z * a 0 = 1 - 1/p := by
      simpa only [a, U, p, pow_zero, one_mul, Nat.sub_zero] using laplaceJet_last hn hz
    have ht : z * a (n-1) = z^n * (1 - z^n/p) := by
      rw [show a (n-1) = z^(n-1) * (1-z^n/p) by simp [a, U, p, laplaceJet],
        ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    linear_combination z * h1 + z * h2 + hs + h0 + ht - hp
  have hd : p ≠ 0 := (denom_pos hz.le).ne'
  have hf : (∑ j ∈ range n, (z^j / denom n z) * laplaceJet n z (n-1-j)) =
      (∑ j ∈ range n, a j) / p := by
    rw [sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _
  rw [hf]
  change _ = 1 - _ / p^2
  field_simp at he ⊢
  linarith only [he]

#print axioms initial_energy

end KiwiLean.R411
