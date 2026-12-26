import KiwiLean.R033.JumpSymbol

/-! The lattice symbol approximates the sech Fourier transform with error at most one mesh times the frequency. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpAverage_bound {h s x : ℝ} {i : ℤ} (hx : x ∈ jumpBin h i) :
    |jumpAverage h s i - cos (x*s)| ≤ h * |s| := by
  obtain ⟨hl,hr⟩ := hx
  have point (y : ℝ) (hy : |y-x| ≤ h) :
      |cos (y*s) - cos (x*s)| ≤ h*|s| := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [←sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have l := abs_le.mp (point ((i:ℝ)*h) (abs_le.mpr (by constructor <;> linarith)))
  have r := abs_le.mp (point (((i:ℝ)+1)*h) (abs_le.mpr (by constructor <;> linarith)))
  unfold jumpAverage
  rw [abs_le]
  constructor <;> linarith

theorem jumpCosine_integrable (s : ℝ) :
    Integrable (fun x => sechDensity x * cos (x*s)) := by
  apply sechDensity_int.mono' (sechDensity_cont.mul
    (continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  change ‖sechDensity x * cos (x*s)‖ ≤ sechDensity x
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (sechDensity_pos _)]
  exact mul_le_of_le_one_right (sechDensity_pos _).le (abs_cos_le_one _)

theorem jumpSymbol_error {h : ℝ} (hp : 0 < h) (s : ℝ) :
    |jumpSymbol h s - (cosh (π*s))⁻¹| ≤ h * |s| := by
  let f := fun x => sechDensity x * cos (x*s)
  let d := h*|s|
  have hs := jumpBin_mass hp (jumpCosine_integrable s)
  rw [sech_cosine] at hs
  have diff := (jumpSymbol_cells hp s).sub hs
  have budget := (jumpCell_sum hp).mul_right d
  rw [one_mul] at budget
  have step (i : ℤ) :
      |jumpCell h i * jumpAverage h s i - ∫ x in jumpBin h i, f x| ≤ jumpCell h i * d := by
    rw [jumpCell_eq hp,← integral_mul_const,← integral_mul_const,
      ←integral_sub (sechDensity_int.integrableOn.mul_const _) (jumpCosine_integrable s).integrableOn]
    refine abs_integral_le_integral_abs.trans ?_
    apply setIntegral_mono_on
      ((sechDensity_int.mul_const _).sub (jumpCosine_integrable s)).abs.integrableOn
      (sechDensity_int.mul_const _).integrableOn measurableSet_Ioc
    intro x hx
    change |sechDensity x * jumpAverage h s i - sechDensity x * cos (x*s)| ≤ sechDensity x * d
    rw [←mul_sub,abs_mul,abs_of_pos (sechDensity_pos _)]
    exact mul_le_mul_of_nonneg_left (jumpAverage_bound hx) (sechDensity_pos _).le
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (step i)).1) budget.neg diff,
    hasSum_le (fun i => (abs_le.mp (step i)).2) diff budget⟩

#print axioms jumpSymbol_error
end KiwiLean.R033
