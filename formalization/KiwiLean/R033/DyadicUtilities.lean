import KiwiLean.R033.PrimitiveProfile
import Mathlib.MeasureTheory.Measure.Prod
/-! Spatial profile and the exact middle-coordinate rearrangement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
theorem profile_half (s t:ℝ):blockProfile s t≤exp (-(1/2:ℝ)*|t-s|):=by
  unfold blockProfile
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply exp_le_exp.mpr;linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
    apply exp_le_exp.mpr;linarith

theorem middle_rewire {U V W:Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    (l:Measure U) (b:Measure V) (r:Measure W) [IsProbabilityMeasure l] [IsProbabilityMeasure b] [IsProbabilityMeasure r]:
    MeasurePreserving (fun z:(U×W)×V=>((z.1.1,z.2),z.1.2)) ((l.prod r).prod b) ((l.prod b).prod r):=
  ((measurePreserving_prodAssoc l b r).symm _).comp
    (((MeasurePreserving.id l).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc l r b))

#print axioms middle_rewire
end KiwiLean.R033
