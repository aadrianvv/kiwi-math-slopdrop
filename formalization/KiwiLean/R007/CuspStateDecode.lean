import KiwiLean.R007.CuspStateCoordinates
import KiwiLean.R007.PinFamilyGram
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
theorem causal_decoded {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {T : ℝ} (ht : 0≤T) {q : ℚ} (hq : grid T q=T) :
    ∀ᵐ w ∂P, let z : SheetTrace := fun i => J (causalFamily T i) w
             traceLeft z = state J hidden 0 w ∧ traceRight q z = state J hidden T w := by
  filter_upwards [lpin_ae J 0,rpin_ae J T] with w p f
  change fromPast (J ((hidden 0).load (grid T 0)) w) (J (leftPin 0) w)=_ ∧
    fromFuture (J ((hidden 0).load (grid T q)) w) (J (rightPin T) w)=_
  rw [grid_zero ht,hq,p,f]
  exact ⟨fromPast_recovers _,fromFuture_recovers _⟩
end KiwiLean.R007.Gaussian
