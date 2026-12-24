import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
/-! Product-rectangle convergence can legitimately be used on moving
endpoint tests once the *joint* conditioned law is uniformly dominated.
No independence or convergence of the events under the rare laws is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped symmDiff Topology
theorem moving_cap_event_stability {I X:Type*} [MeasurableSpace X] {l:Filter I}
    {Q:I→Measure X} [∀i,IsFiniteMeasure (Q i)] {W:Measure X}
    {E:I→Set X} {A:Set X} (mE:∀i,MeasurableSet (E i)) (mA:MeasurableSet A) {K:ℝ}
    (dom:∀i s,MeasurableSet s→(Q i).real s≤K*Real.sqrt (W.real s))
    (small:Tendsto (fun i=>W.real (E i ∆ A)) l (𝓝 0)) {a:ℝ}
    (fixed:Tendsto (fun i=>(Q i).real A) l (𝓝 a)) :
    Tendsto (fun i=>(Q i).real (E i)) l (𝓝 a) := by
  let e:=fun i=>K*Real.sqrt (W.real (E i ∆ A))
  have er:Tendsto e l (𝓝 0):=by simpa only [e,sqrt_zero,mul_zero] using small.sqrt.const_mul K
  have B(i):|(Q i).real (E i)-(Q i).real A|≤e i:=
    (abs_measureReal_sub_le_measureReal_symmDiff (mE i).nullMeasurableSet mA.nullMeasurableSet).trans
      (dom i _ ((mE i).symmDiff mA))
  have low:Tendsto (fun i=>(Q i).real A-e i) l (𝓝 a):=by simpa only [sub_zero] using fixed.sub er
  have up:Tendsto (fun i=>(Q i).real A+e i) l (𝓝 a):=by simpa only [add_zero] using fixed.add er
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i=>by linarith only [(abs_le.mp (B i)).1]) (fun i=>by linarith only [(abs_le.mp (B i)).2])
#print axioms moving_cap_event_stability
end KiwiLean.R007.Gaussian
