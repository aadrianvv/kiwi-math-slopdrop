import KiwiLean.R398.StopDrivingPower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cardy's normalized one-dimensional primitive

The integral of [y(1-y)]^(-2/3) is a convergent beta integral.
The normalized primitive is twice continuously differentiable in the
open interval. We never differentiate at its singular endpoints.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

def kernel (y : ℝ) : ℝ := (y*(1-y))^(-2/3:ℝ)
def area : ℝ := ∫ y in (0:ℝ)..1, kernel y
def G (y : ℝ) : ℝ := (∫ t in (0:ℝ)..y, kernel t) / area
def density (y : ℝ) := kernel y / area

theorem kernel_integrable : IntervalIntegrable kernel volume 0 1 := by
  have p : 0 < (1/3:ℂ).re := by norm_num
  have h := (Complex.betaIntegral_convergent p p).norm
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h ⊢
  apply h.congr_fun _ measurableSet_Ioo
  intro t ht
  change ‖(t:ℂ)^((1/3:ℂ)-1) * (1-(t:ℂ))^((1/3:ℂ)-1)‖ = kernel t
  have q := sub_pos.mpr ht.2
  rw [norm_mul,show 1-(t:ℂ) = ((1-t:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.norm_cpow_eq_rpow_re_of_pos q,
    kernel,mul_rpow ht.1.le q.le]
  norm_num

theorem area_pos : 0 < area := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp kernel_integrable
  have a : (∫ _ in Ioo (0:ℝ) 1, (1:ℝ)) ≤ ∫ y in Ioo (0:ℝ) 1, kernel y := by
    apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo];finiteness)) hi measurableSet_Ioo
    intro x h
    exact one_le_rpow_of_pos_of_le_one_of_nonpos (mul_pos h.1 (sub_pos.mpr h.2))
      (by nlinarith [h.1,h.2]) (by norm_num)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo] at a
  norm_num at a
  rw [area,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  linarith

theorem G_zero : G 0 = 0 := by simp [G]
theorem G_one : G 1 = 1 := div_self area_pos.ne'

theorem positive {y : ℝ} (h : y ∈ Ioo (0:ℝ) 1) : 0 < y*(1-y) :=
  mul_pos h.1 (sub_pos.mpr h.2)

theorem density_pos {y : ℝ} (h : y ∈ Ioo (0:ℝ) 1) : 0 < density y :=
  div_pos (rpow_pos_of_pos (positive h) _) area_pos

theorem kernel_smooth {y : ℝ} (h : y ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 1 kernel y := by
  have a : ContDiffAt ℝ 1 (fun t : ℝ => t*(1-t)) y := by fun_prop
  exact a.rpow_const_of_ne (positive h).ne'

theorem G_deriv {y : ℝ} (h : y ∈ Ioo (0:ℝ) 1) : HasDerivAt G (density y) y := by
  have i : IntervalIntegrable kernel volume 0 y := kernel_integrable.mono_set (by
    rw [uIcc_of_le h.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right h.2.le)
  exact (intervalIntegral.integral_hasDerivAt_right i
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun x hx => (kernel_smooth hx).continuousAt) y h)
    (kernel_smooth h).continuousAt).div_const area

theorem G_smooth {y : ℝ} (h : y ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 2 G y := by
  have eq : (2 : WithTop ℕ∞) = ↑(1:ℕ) + 1 := by norm_num
  rw [eq,contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fun x => density x • (1 : ℝ →L[ℝ] ℝ),⟨Ioo (0:ℝ) 1,isOpen_Ioo.mem_nhds h,?_⟩,?_⟩
  · intro x hx
    have d := (G_deriv hx).hasFDerivAt
    have e : ContinuousLinearMap.toSpanSingleton ℝ (density x) =
        density x • (1 : ℝ →L[ℝ] ℝ) := by apply ContinuousLinearMap.ext;intro t;simp [mul_comm]
    rwa [e] at d
  · exact ((kernel_smooth h).div_const area).smul contDiffAt_const

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
