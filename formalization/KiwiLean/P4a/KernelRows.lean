import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Row-wise application of a square-integrable kernel, including the
pointwise Cauchy inequality and the full L² operator norm estimate. -/
namespace KiwiLean.P4a
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}

theorem sq_integral_toLp {f : S → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,pow_two]

theorem sq_integral_lp (f : Lp ℝ 2 μ) :
    (∫ x, (f x)^2 ∂μ) = ‖f‖^2 := by
  rw [sq_integral_toLp (Lp.memLp f),Lp.toLp_coeFn]

theorem inner_rows (f g : Lp ℝ 2 μ) :
    ⟪f,g⟫ = ∫ x, f x * g x ∂μ := by
  simp only [L2.inner_def,Real.inner_apply]

theorem row_cauchy {u : S → ℝ} (hu : MemLp u 2 μ) (f : Lp ℝ 2 μ) :
    (∫ x, u x * f x ∂μ)^2 ≤ (∫ x, (u x)^2 ∂μ) * ‖f‖^2 := by
  have he : (∫ x, u x * f x ∂μ) = ⟪hu.toLp u,f⟫ := by
    rw [inner_rows]
    exact integral_congr_ae (hu.coeFn_toLp.symm.mul EventuallyEq.rfl)
  rw [he,sq_integral_toLp hu,pow_two,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le _ _

variable [IsFiniteMeasure μ] {k : S × S → ℝ}

def kernelRow (μ : Measure S) (k : S × S → ℝ) (f : Lp ℝ 2 μ) (x : S) :=
  ∫ y, k (x,y) * f y ∂μ

theorem kernelOp_integrable (hk : MemLp k 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ k (x,y) * f y) μ :=
  (hk.integrable_mul ((Lp.memLp f).comp_snd μ)).prod_right_ae

theorem kernelRow_bound (hk : MemLp k 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (kernelRow μ k f x)^2 ≤ (∫ y, k (x,y)^2 ∂μ) * ‖f‖^2 := by
  filter_upwards [hk.aestronglyMeasurable.prodMk_left,hk.integrable_sq.prod_right_ae] with x hm hi
  exact row_cauchy ((memLp_two_iff_integrable_sq hm).mpr hi) f

theorem kernelRow_mem (hk : MemLp k 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    MemLp (kernelRow μ k f) 2 μ := by
  have hm : AEStronglyMeasurable (kernelRow μ k f) μ :=
    (hk.integrable_mul ((Lp.memLp f).comp_snd μ)).aestronglyMeasurable.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  refine (hk.integrable_sq.integral_prod_left.mul_const (‖f‖^2)).mono' (hm.pow 2) ?_
  filter_upwards [kernelRow_bound hk f] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hx

theorem kernelRow_norm (hk : MemLp k 2 (μ.prod μ)) (f : Lp ℝ 2 μ) :
    ‖(kernelRow_mem hk f).toLp _‖ ≤ ‖hk.toLp k‖ * ‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← sq_integral_toLp (kernelRow_mem hk f),mul_pow,← sq_integral_toLp hk,
    integral_prod _ hk.integrable_sq,← integral_mul_const]
  exact integral_mono_ae (kernelRow_mem hk f).integrable_sq
    (hk.integrable_sq.integral_prod_left.mul_const _) (kernelRow_bound hk f)

#print axioms kernelOp_integrable
#print axioms kernelRow_norm
end
end KiwiLean.P4a
