import KiwiLean.R404.Dec23GPSAngularRiskCore
import KiwiLean.R404.Dec23GPSOwnBitCore

/-! Local two-field own-clock factorization without any global quad family. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSLocal

private theorem prod_real_test (μ ν : Measure Config) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Config × Config)) (mS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ w, ν.real (Prod.mk w ⁻¹' S) ∂μ := by
  rw [measureReal_def,Measure.prod_apply mS]
  exact (integral_toReal (measurable_measure_prodMk_left mS).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

private theorem measurable_own_active (i : Site) : MeasurableSet {p : Config × Config | p.2 i=true} := by
  change MeasurableSet ((fun p : Config × Config => p.2 i) ⁻¹' ({true} : Set Bool))
  exact ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton true)

theorem local_angular_factor (i : Site) (t : ℕ) {keep : Config → Set Site} (meas : ∀j,MeasurableSet {w | j∈keep w})
    (q : Bias) :
    ((siteLaw half).prod (siteLaw q)).real ({p : Config × Config | p.2 i=true} ∩ angularRisk i t keep) =
    q.val*((siteLaw half).prod (siteLaw q)).real (angularRisk i t keep) := by
  have E := meas_angularRisk i t meas
  have A := measurable_own_active i
  rw [prod_real_test _ _ _ (A.inter E),prod_real_test _ _ _ E,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  apply own_bit_factor i q _ (measurable_prodMk_left E)
  intro x y same
  exact and_congr_right (fun _ => developing_local (fun _ _ => rfl) (fun j hj => same j hj.2))

#print axioms local_angular_factor
end KiwiLean.R404.Triangular.GPSPlane
