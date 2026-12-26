import KiwiLean.S0009.NearWitness
import Mathlib.Probability.Moments.SubGaussian

/-! The simple symmetric walk and its increment cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

structure Simple (μ : Measure Path) : Prop where
  independent : iIndepFun coordinate μ
  step : ∀ i, ∀ᵐ w ∂μ, w i = 1 ∨ w i = -1
  fair : ∀ i, μ.real {w | w i = 1} = 1/2

namespace Simple

variable {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
include S

lemma mean_zero (i : ℕ) : (∫ w, (w i:ℝ) ∂μ) = 0 := by
  let A := {w : Path | w i = 1}
  have me : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have E : (fun w : Path => (w i:ℝ)) =ᵐ[μ] fun w => A.indicator (fun _ => (2:ℝ)) w - 1 := by
    filter_upwards [S.step i] with w p
    rcases p with p|p <;> norm_num [A,indicator,p]
  rw [integral_congr_ae E,integral_sub ((integrable_const _).indicator me) (integrable_const _),
    integral_indicator_const _ me,show μ.real A = 1/2 from S.fair i]
  norm_num

lemma subgaussian (i : ℕ) : HasSubgaussianMGF (fun w : Path => (w i:ℝ)) 1 μ := by
  have me : Measurable (fun w : Path => (w i:ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (measurable_pi_apply _)
  have bd : ∀ᵐ w ∂μ, (w i:ℝ) ∈ Icc (-1:ℝ) 1 := by
    filter_upwards [S.step i] with w p
    rcases p with p|p <;> norm_num [p]
  have Q : ((‖(1:ℝ) - -1‖₊ / 2) ^ 2) = 1 := by
    apply NNReal.eq
    norm_num
  rw [←Q]
  exact hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero me.aemeasurable bd (S.mean_zero i)

theorem gaussian_cost : GaussianCost μ := by
  intro m n mn u up
  have H : iIndepFun (fun i (w : Path) => (w (m+i):ℝ)) μ :=
    (S.independent.precomp (show Function.Injective (fun i => m+i) from
      fun _ _ e => Nat.add_left_cancel e)).comp
      (fun _ (z : ℤ) => (z:ℝ)) (fun _ => measurable_of_countable _)
  have B := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun H
    (n := n-m) (fun i _ => S.subgaussian (m+i)) up
  simpa only [position,shift,Int.cast_sum,Nat.cast_sub mn.le,NNReal.coe_one,mul_one,neg_div] using B

end Simple
end KiwiLean.S0009
