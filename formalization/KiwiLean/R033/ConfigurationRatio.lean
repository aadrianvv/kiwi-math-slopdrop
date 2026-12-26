import Mathlib.MeasureTheory.Measure.Real
/-! Remove a conditional normalization even when the relaxed event is null. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory Set
theorem configuration_ratio {X:Type*}[MeasurableSpace X](V:Measure X)[IsFiniteMeasure V]
    (A B:Set X){Z M K:ℝ}(p:V.real (A∩B)/V.real A≤M)(cap:V.real A≤K*Z)
    (pm:0≤M)(pk:0≤K)(pz:0≤Z):V.real (A∩B)≤(K*Z)*M:=by
  by_cases z:V.real A=0
  · have H:V.real (A∩B)≤V.real A:=measureReal_mono inter_subset_left
    exact (H.trans_eq z).trans (mul_nonneg (mul_nonneg pk pz) pm)
  · have pos:0<V.real A:=lt_of_le_of_ne measureReal_nonneg (Ne.symm z)
    exact ((div_le_iff₀ pos).mp p).trans ((mul_le_mul_of_nonneg_left cap pm).trans_eq (mul_comm ..))
#print axioms configuration_ratio
end KiwiLean.R033
