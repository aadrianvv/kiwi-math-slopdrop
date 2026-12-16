import KiwiLean.R404.DensityUniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! R404: normalization of the symmetric triangular kernel used to recover
ordinary compactly supported tests from tent tests. -/

open Filter MeasureTheory Set
open scoped Topology

namespace KiwiLean.R404

theorem tent_eq_zero_of_far {c r x : ℝ} (h : r ≤ dist x c) : tent c r x = 0 := by
  simp [tent, max_eq_left (sub_nonpos.mpr h)]

theorem continuous_tent_uncurry (r : ℝ) :
    Continuous (fun p : ℝ × ℝ => tent p.1 r p.2) :=
  continuous_const.max (continuous_const.sub (continuous_snd.dist continuous_fst))

theorem tent_integral (c : ℝ) {r : ℝ} (hr : 0 < r) : (∫ x, tent c r x) = r^2 := by
  have ab : c-r ≤ c+r := by linarith
  have support : (∫ x in Icc (c-r) (c+r), tent c r x) = ∫ x, tent c r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    apply tent_eq_zero_of_far
    rw [Real.dist_eq]
    by_contra! h
    exact hx ⟨by linarith [neg_lt_of_abs_lt h], by linarith [lt_of_abs_lt h]⟩
  rw [← support, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ab]
  let t (x : ℝ) := tent c r x
  have ct : Continuous t := (tent_lipschitz c r).continuous
  have hcL : c-r ≤ c := by linarith
  have hcR : c ≤ c+r := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ct.intervalIntegrable (c-r) c) (ct.intervalIntegrable c (c+r))]
  have eL : (∫ x in (c-r)..c, tent c r x) = ∫ x in (c-r)..c, r+(x-c) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hcL] at hx
    rw [tent, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
    rw [max_eq_right (by linarith [hx.1])]
    ring
  have eR : (∫ x in c..(c+r), tent c r x) = ∫ x in c..(c+r), r-(x-c) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hcR] at hx
    rw [tent, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1),
      max_eq_right (by linarith [hx.2])]
  have part (u v : ℝ) : (∫ x in u..v, x-c) = (∫ x in u..v, x) - ∫ x in u..v, c :=
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable u v) intervalIntegrable_const
  have al : (∫ x in (c-r)..c, r+(x-c)) =
      (∫ x in (c-r)..c, r) + ∫ x in (c-r)..c, x-c :=
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
  have ar : (∫ x in c..(c+r), r-(x-c)) =
      (∫ x in c..(c+r), r) - ∫ x in c..(c+r), x-c :=
    intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_id.sub continuous_const).intervalIntegrable _ _)
  rw [eL,eR,al,ar,part,part]
  simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
  ring

noncomputable def tentKernel (r x y : ℝ) : ℝ := tent x r y / r^2

theorem tentKernel_integral (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y, tentKernel r x y) = 1 := by
  unfold tentKernel
  rw [integral_div, tent_integral x hr]
  exact div_self (pow_ne_zero _ hr.ne')

#print axioms tent_integral
#print axioms tentKernel_integral

end KiwiLean.R404
