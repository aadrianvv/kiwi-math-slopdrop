import KiwiLean.R199.CrossingScales

/-!
# Integrating the short excess above 2 log t

An affine cap has a triangular excess. In the case of small tau it is
important to retain the gain from the reduced slope.
-/

namespace KiwiLean.R199.Crossing

open Real MeasureTheory
noncomputable section

def J (x : ℝ) := 2*(x*log x-x+1)

theorem J_one : J 1 = 0 := by simp [J]

theorem J_deriv {x : ℝ} (p : 0 < x) : HasDerivAt J (2*log x) x := by
  convert (((((hasDerivAt_id' x).mul (hasDerivAt_log p.ne')).sub (hasDerivAt_id' x)).add_const 1).const_mul 2) using 1
  · rfl
  field_simp
  ring

theorem J_int {u v : ℝ} (up : 0 < u) (le : u ≤ v) :
    IntervalIntegrable (fun t => 2*log t) volume u v := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.mul
  exact continuousOn_id.log fun t ht => (up.trans_le
    ((Set.uIcc_of_le le ▸ ht : t ∈ Set.Icc u v).1)).ne'

theorem J_eq {u v : ℝ} (up : 0 < u) (le : u ≤ v) :
    (∫ t in u..v, 2*log t) = J v - J u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (J_int up le)
  intro x hx
  rw [Set.uIcc_of_le le] at hx
  exact J_deriv (up.trans_le hx.1)

private theorem triangle {u v z w : ℝ} (le : u ≤ v) (zp : 0 ≤ z) (wp : 0 < w) :
    (∫ t in u..v, max 0 (z-w*(t-u))) ≤ z^2/(2*w) := by
  let d := u + z/w
  have ud : u ≤ d := le_add_of_nonneg_right (div_nonneg zp wp.le)
  have cut : w*(d-u) = z := by unfold d; field_simp;ring
  have part (x : ℝ) (ux : u ≤ x) (xd : x ≤ d) :
      (∫ t in u..x, max 0 (z-w*(t-u))) ≤ z^2/(2*w) := by
    have eq : (∫ t in u..x, max 0 (z-w*(t-u))) = ∫ t in u..x, z-w*(t-u) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le ux] at ht
      exact max_eq_right (sub_nonneg.mpr (by nlinarith [ht.2]))
    have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ => z*(t-u)-w*(t-u)^2/2) (z-w*(t-u)) t := by
      have h := (hasDerivAt_id' t).sub_const u
      convert (h.const_mul z).sub (((h.pow 2).const_mul w).div_const 2) using 1
      norm_num
      ring
    have hi : IntervalIntegrable (fun t => z-w*(t-u)) volume u x :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [eq,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hi]
    apply (le_div_iff₀ (by positivity : 0 < 2*w)).mpr
    linarith [sq_nonneg (z-w*(x-u))]
  rcases le_total v d with h|h
  · exact part v le h
  have hi (r s : ℝ) : IntervalIntegrable (fun t => max 0 (z-w*(t-u))) volume r s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have zero : (∫ t in d..v, max 0 (z-w*(t-u))) = ∫ _t in d..v, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h] at ht
    exact max_eq_left (sub_nonpos.mpr (by nlinarith [ht.1]))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi u d) (hi d v),zero,
    intervalIntegral.integral_zero,add_zero]
  exact part d ud le_rfl

theorem triangle_area {u v z w e : ℝ} (up : 0 < u) (le : u ≤ v) (zp : 0 ≤ z)
    (wp : 0 < w) {f : ℝ → ℝ} (fi : IntervalIntegrable f volume u v)
    (bound : ∀ t : ℝ, u ≤ t → t ≤ v → f t ≤ 2*log t + max 0 (z-w*(t-u)) + e) :
    (∫ t in u..v, f t) ≤ J v - J u + z^2/(2*w) + (v-u)*e := by
  have hi : IntervalIntegrable (fun t => max 0 (z-w*(t-u))) volume u v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hj := J_int up le
  apply (intervalIntegral.integral_mono_on le fi ((hj.add hi).add
    (intervalIntegrable_const (c := e))) fun t ht => bound t ht.1 ht.2).trans
  rw [intervalIntegral.integral_add (hj.add hi) intervalIntegrable_const,
    intervalIntegral.integral_add hj hi,J_eq up le,intervalIntegral.integral_const,smul_eq_mul]
  linarith [triangle le zp wp]

end
end KiwiLean.R199.Crossing
