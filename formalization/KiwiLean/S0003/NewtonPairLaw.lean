import KiwiLean.S0003.NewtonLimit

/-! Probability laws on translated unit spheres and their equally
weighted mixture. The energy is the full singular energy, with no
diagonal cancellation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def surfaceLaw (x : Space d) :=
  (uniform d).map (fun θ : Direction d => x+θ.val)

def pairLaw (x y : Space d) :=
  (2:ℝ≥0∞)⁻¹ • (surfaceLaw x + surfaceLaw y)

lemma shift_meas (x : Space d) :
    Measurable (fun θ : Direction d => x+θ.val) :=
  (continuous_const.add continuous_subtype_val).measurable

def interaction (μ ν : Measure (Space d)) :=
  ∫⁻ x, ∫⁻ y, weight x y ∂ν ∂μ

def energy (μ : Measure (Space d)) := interaction μ μ

lemma surface_full (x : Space d) : ∀ᵐ w ∂surfaceLaw x, ‖w-x‖ = 1 := by
  apply (ae_map_iff (shift_meas x).aemeasurable
    (show MeasurableSet {w | ‖w-x‖ = 1} from
      measurableSet_eq_fun (measurable_id.sub measurable_const).norm measurable_const)).mpr
  exact Eventually.of_forall fun θ => by simp

lemma pair_inside (x y : Space d) :
    ∀ᵐ w ∂pairLaw x y, w ∈ Metric.closedBall x 1 ∪ Metric.closedBall y 1 := by
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  exact ⟨(surface_full x).mono fun w h => Or.inl (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.le)),
    (surface_full y).mono fun w h => Or.inr (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact h.le))⟩

variable [nz : NeZero d]

instance surface_prob (x : Space d) : IsProbabilityMeasure (surfaceLaw x) :=
  (Measure.isProbabilityMeasure_map_iff (shift_meas x).aemeasurable).mpr inferInstance

instance pair_prob (x y : Space d) : IsProbabilityMeasure (pairLaw x y) where
  measure_univ := by
    rw [pairLaw,Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,smul_eq_mul,
      one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by finiteness)]

include nz

lemma surface_inner (x : Space d) :
    Measurable (fun z => ∫⁻ w, weight z w ∂surfaceLaw x) :=
  (weight_cont (d := d)).measurable.lintegral_prod_right

lemma energy_pair (x y : Space d) :
    energy (pairLaw x y) = (2:ℝ≥0∞)⁻¹ *
      (2⁻¹ * (interaction (surfaceLaw x) (surfaceLaw x) +
        interaction (surfaceLaw x) (surfaceLaw y)) +
       2⁻¹ * (interaction (surfaceLaw y) (surfaceLaw x) +
        interaction (surfaceLaw y) (surfaceLaw y))) := by
  unfold energy interaction pairLaw
  simp_rw [lintegral_smul_measure,smul_eq_mul,lintegral_add_measure]
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left (surface_inner x),lintegral_add_left (surface_inner x)]

end Newton
end KiwiLean.S0003
