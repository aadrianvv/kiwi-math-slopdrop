import KiwiLean.S0012.SpineContraction
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity

/-! Work directly with the real L² norm of measurable tests. This avoids
constructing a quotient-space operator merely to iterate bounded tilted
indicator tests on actual trees. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem real_L2norm_sq (Q : Measure Ω) (f : Ω→ℝ) (hf : MemLp f 2 Q) :
    (lpNorm f 2 Q)^2=(∫⁻ T,ENNReal.ofReal ((f T)^2) ∂Q).toReal := by
  have E := ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (ae_of_all _ fun T=>sq_nonneg _)
  have nn : 0≤∫ T,(f T)^2 ∂Q := integral_nonneg fun _=>sq_nonneg _
  rw [←E,ENNReal.toReal_ofReal nn,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num
  rw [←Real.sqrt_eq_rpow,Real.sq_sqrt nn]

theorem real_L2norm_bound_of_energy (Q : Measure Ω) (f g : Ω→ℝ)
    (hf : Measurable f) (hg : MemLp g 2 Q)
    (H : (∫⁻ T,ENNReal.ofReal ((f T)^2) ∂Q)≤∫⁻ T,ENNReal.ofReal ((g T)^2) ∂Q) :
    MemLp f 2 Q ∧ lpNorm f 2 Q≤lpNorm g 2 Q := by
  have E := ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (ae_of_all _ fun T=>sq_nonneg _)
  have hG : (∫⁻ T,ENNReal.ofReal ((g T)^2) ∂Q)≠∞ := E ▸ ENNReal.ofReal_ne_top
  have hF := ne_top_of_le_ne_top hG H
  have hI : Integrable (fun T => (f T)^2) Q := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _=>sq_nonneg _)).mpr (lt_top_iff_ne_top.mpr hF)
  have hLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hI
  refine ⟨hLp,?_⟩
  have hsq := (ENNReal.toReal_le_toReal hF hG).mpr H
  rw [←real_L2norm_sq Q f hLp,←real_L2norm_sq Q g hg] at hsq
  exact le_of_sq_le_sq hsq lpNorm_nonneg

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
theorem actual_spine_L2_contraction (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (m : ℝ) (hm : 0<m) (n : ℕ) (hmean : offspringMean ν=ENNReal.ofReal m)
    (hWp : ∀ T,0≤w T) (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hSum : ∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T)
    (hgLp : MemLp g 2 (spineLaw ν (fun T=>ENNReal.ofReal (w T)))) :
    let Q:=spineLaw ν (fun T=>ENNReal.ofReal (w T))
    MemLp (spineAverageReal w g n) 2 Q ∧ lpNorm (spineAverageReal w g n) 2 Q≤lpNorm g 2 Q := by
  let Q:=spineLaw ν (fun T=>ENNReal.ofReal (w T))
  have hP : Measurable (spineAverageReal w g n) :=
    (measurable_generationTestReal n (hw.mul hg)).div (measurable_generationTestReal n hw)
  exact real_L2norm_bound_of_energy Q _ _ hP hgLp (spine_depth_L2_contract ν w g hw hg m hm n hmean hWp hwp hSum)

#print axioms real_L2norm_sq
#print axioms actual_spine_L2_contraction
end
end KiwiLean.S0012
