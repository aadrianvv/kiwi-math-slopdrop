import KiwiLean.R007.NoiseVariance
/-! Uniform positive interior covariance column on each finite positive-length window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped RealInnerProductSpace
theorem window_interior_column {T t : ℝ} (hT : 0≤T) (ht : t∈Icc 0 T) :
    T*((1/2)*exp (-T)) ≤ ⟪interior T t,interior T 0⟫ := by
  let k : ℝ := (1/2)*exp (-T)
  have f : Continuous (fun x : ℝ => cusp (x-t)*cusp (x-0)) :=
    (cusp_continuous.comp (continuous_id.sub continuous_const)).mul
      (cusp_continuous.comp (continuous_id.sub continuous_const))
  have H := setIntegral_mono_on (integrableOn_const (μ:=volume) (C:=k) (s:=Ioc (0:ℝ) T) (by simp))
    (f.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc (fun x hx => by
      change k ≤ cusp (x-t)*cusp (x-0)
      rw [cusp_product]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      have hxt : |x-t|≤T := abs_le.mpr ⟨by linarith [hx.1,ht.2],by linarith [hx.2,ht.1]⟩
      rw [sub_zero,abs_of_nonneg hx.1.le]
      linarith [hx.2])
  rw [interior,interior,restricted_inner]
  simpa only [setIntegral_const,Real.volume_real_Ioc_of_le hT,sub_zero,smul_eq_mul,k] using H

#print axioms window_interior_column
end KiwiLean.R007.Gaussian
