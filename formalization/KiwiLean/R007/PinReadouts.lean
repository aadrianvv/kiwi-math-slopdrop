import KiwiLean.R007.PinGram
/-! The two signed state readouts really are the exterior linear Gaussian coordinates almost surely. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
def leftRead (z : State) : ℝ := ((z 0)-(z 1))/2
def rightRead (z : State) : ℝ := ((z 0)+(z 1))/2
theorem lpin_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t : ℝ) :
    ⇑(J (leftPin t)) =ᵐ[P] fun w => leftRead (state J hidden t w) := by
  let A := J ((hidden 0).load t)
  let B := J ((hidden 1).load t)
  rw [leftPin,map_smul,map_sub]
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (A-B), Lp.coeFn_sub A B] with w H K
  change ((1/2:ℝ) • (A-B)) w = (A w-B w)/2
  rw [H]
  change 1/2 * (A-B) w = _
  rw [K]
  change 1/2 * (A w - B w) = (A w - B w)/2
  ring
theorem rpin_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (t : ℝ) :
    ⇑(J (rightPin t)) =ᵐ[P] fun w => rightRead (state J hidden t w) := by
  let A := J ((hidden 0).load t)
  let B := J ((hidden 1).load t)
  rw [rightPin,map_smul,map_add]
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (A+B), Lp.coeFn_add A B] with w H K
  change ((1/2:ℝ) • (A+B)) w = (A w+B w)/2
  rw [H]
  change 1/2 * (A+B) w = _
  rw [K]
  change 1/2 * (A w + B w) = (A w + B w)/2
  ring

#print axioms lpin_ae
#print axioms rpin_ae
end KiwiLean.R007.Gaussian
