import KiwiLean.R404.Dec25CorridorCommonRoomLimit
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Continuity of a scalar observation at a single non-atomic level on
one actual weak-state coupling. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Set Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem scalar_threshold_on_coupling {Ω X:Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ:Measure Ω)[IsFiniteMeasure μ] (ν:Measure X)(x:ℕ→Ω→X)(s:Ω→X)
    (mx:∀n,Measurable (x n))(law:MeasurePreserving s μ ν)
    (cv:∀ᵐ w ∂μ,Tendsto (fun n=>x n w) atTop (𝓝 (s w)))
    (f:C(X,ℝ))(t:ℝ)(clear:ν {z|f z=t}=0):
    let V:Set X:={z|f z<t}
    Tendsto (fun n=>μ.real (errors (x n ⁻¹' V) (s ⁻¹' V))) atTop (𝓝 0):=by
  let V:Set X:={z|f z<t}
  have mv:MeasurableSet V:=measurableSet_lt f.continuous.measurable measurable_const
  have a:∀ᵐ z ∂ν, f z≠t:=ae_iff.mpr (by simpa only [not_not] using clear)
  let A:=fun n=>errors (x n ⁻¹' V) (s ⁻¹' V)
  have me:∀n,MeasurableSet (A n):=fun n=>
    (((mx n) mv).diff (law.measurable mv)).union ((law.measurable mv).diff ((mx n) mv))
  have agree:∀ᵐ w ∂μ,∀ᶠ n in atTop,(w∈A n ↔ w∈(∅:Set Ω)):=by
    filter_upwards [cv,law.quasiMeasurePreserving.ae a] with w h no
    have test: Tendsto (fun n=>f (x n w)) atTop (𝓝 (f (s w))):=(f.continuous.tendsto _).comp h
    rcases no.lt_or_gt with below|above
    · filter_upwards [test.eventually_lt_const below] with n ok
      simp [A,errors,V,ok,below]
    · filter_upwards [test.eventually_const_lt above] with n ok
      simp [A,errors,V,ok.not_gt,above.not_gt]
  have z:=tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty me agree
  have z0:Tendsto (fun n=>μ (A n)) atTop (𝓝 0):=by simpa only [measure_empty] using z
  exact (ENNReal.tendsto_toReal_zero_iff (fun n=>measure_ne_top μ (A n))).mpr z0

#print axioms scalar_threshold_on_coupling
end KiwiLean.R404.GPSRoom
end

