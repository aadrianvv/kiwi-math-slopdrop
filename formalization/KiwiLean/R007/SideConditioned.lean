import KiwiLean.R007.GeometricSide
/-! Restoring the exact literal conditional law on each positive-probability side. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
theorem atSide_supported (q:Tilt)(d:ℕ)(s:Set DurfeeCode):
    atSide q d ({u:DurfeeCode|u.d=d}∩s)=atSide q d s := by
  rw [atSide,Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 1
  ext x
  simp
theorem boltz_conditioned_side (q:Tilt)(d:ℕ):
    cond (boltzLaw q) {u:DurfeeCode|u.d=d}=atSide q d := by
  ext s _
  rw [cond_apply MeasurableSet.of_discrete,boltz_side]
  change ((ENNReal.ofReal (normalizer q))⁻¹*ENNReal.ofReal (sideWeight q d))⁻¹*
    ((ENNReal.ofReal (normalizer q))⁻¹*boltzWeight q ({u|u.d=d}∩s))=_
  rw [boltzWeight_slice q d ({u|u.d=d}∩s) (fun _ h=>h.1),atSide_supported,←mul_assoc (ENNReal.ofReal (normalizer q))⁻¹ (ENNReal.ofReal (sideWeight q d))]
  apply ENNReal.inv_mul_cancel_left
  · exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_ne_zero_iff.mpr (sideWeight_pos q d))
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (normalizer_pos q)))
      ENNReal.ofReal_ne_top
#print axioms boltz_conditioned_side
end KiwiLean.R007