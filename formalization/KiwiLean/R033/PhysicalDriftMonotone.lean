import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! Passing a uniform conditional moment bound to the increasing union
that removes the unused high Gaussian sign barrier. No positive lower
bound on the rare-event measure is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter
open scoped ENNReal Topology

theorem monotone_conditional_square {Y:Type*}[MeasurableSpace Y](W:Measure Y)[IsFiniteMeasure W]
    (A:ℕ→Set Y)(ma:∀j,MeasurableSet (A j))(mono:Monotone A)
    (f:Y→ℝ)(I:Integrable f W){C:ℝ}(cp:0≤C)
    (P:∀j,((∫y in A j,f y ∂W)/W.real (A j))^2≤C):
    ((∫y in ⋃j,A j,f y ∂W)/W.real (⋃j,A j))^2≤C:=by
  by_cases z:W.real (⋃j,A j)=0
  · simpa [z] using cp
  have ti:=tendsto_setIntegral_of_monotone ma mono (I.integrableOn (s:=⋃j,A j))
  have tm:Tendsto (fun j=>W.real (A j)) atTop (𝓝 (W.real (⋃j,A j))):=
    (ENNReal.tendsto_toReal (measure_ne_top W _)).comp (tendsto_measure_iUnion_atTop (μ:=W) mono)
  exact le_of_tendsto ((ti.div tm z).pow 2) (Eventually.of_forall P)

#print axioms monotone_conditional_square
end KiwiLean.R033
