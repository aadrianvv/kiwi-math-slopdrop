import KiwiLean.S0006.GaussianPolar
import KiwiLean.S0006.GaussianColumns

/-! The genuine product spherical-direction law almost surely has full
column rank throughout the entire admissible dimensional range. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal BigOperators Matrix
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

instance gaussianColumns_probability : IsProbabilityMeasure (gaussianColumns I J) := by
  unfold gaussianColumns; infer_instance

instance gaussDirectionLaw_probability : IsProbabilityMeasure (gaussDirectionLaw I) :=
  by unfold gaussDirectionLaw; infer_instance

instance gaussDirectionColumns_probability : IsProbabilityMeasure (gaussDirectionColumns I J) := by
  unfold gaussDirectionColumns; infer_instance

instance chiSquaredLaw_card_probability : IsProbabilityMeasure (chiSquaredLaw (Fintype.card I)) :=
  isProbabilityMeasure_gammaMeasure (by exact div_pos (Nat.cast_pos.mpr Fintype.card_pos) (by norm_num)) (by norm_num)

instance chiRadiusSqColumns_probability : IsProbabilityMeasure (chiRadiusSqColumns I J) := by
  unfold chiRadiusSqColumns; infer_instance

theorem chiRadiusSqColumns_pos : ∀ᵐ r ∂chiRadiusSqColumns I J, ∀ i, 0<r i := by
  rw [ae_all_iff]; intro i
  exact Measure.tendsto_eval_ae_ae (i:=i) (μ:=fun _ : J => chiSquaredLaw (Fintype.card I))
    (chiSquared_ae_positive _)

theorem directionColumns_linearIndependent (l : ℕ) (hl : l ≤ Fintype.card I) :
    ∀ᵐ w ∂gaussDirectionColumns I (Fin l), LinearIndependent ℝ w := by
  let R (w : Fin l → EuclideanSpace ℝ I) := fun i => radialDirection (w i)
  have hR : Measurable R := Measurable.of_eval fun i => radialDirection_measurable.comp (measurable_pi_apply i)
  have hpush : (gaussianColumns I (Fin l)).map R = gaussDirectionColumns I (Fin l) :=
    Measure.pi_map_pi (fun _ => radialDirection_measurable.aemeasurable)
  rw [← hpush,ae_map_iff hR.aemeasurable isOpen_setOfPred_linearIndependent.measurableSet]
  have hfull : ∀ᵐ w ∂gaussianColumns I (Fin l), LinearIndependent ℝ w :=
    gaussianColumnLaw_linearIndependent (F:=EuclideanSpace ℝ I) l (by simpa using hl)
  filter_upwards [hfull] with w hw
  change LinearIndependent ℝ (fun i => ((‖w i‖:ℝ)⁻¹) • w i)
  exact hw.units_smul (fun i => Units.mk0 ((‖w i‖:ℝ)⁻¹) (inv_ne_zero (norm_ne_zero_iff.mpr (hw.ne_zero i))))

end KiwiLean.S0006
#print axioms KiwiLean.S0006.directionColumns_linearIndependent
