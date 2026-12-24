import KiwiLean.R007.ExteriorBoxMass
import KiwiLean.R007.AbstractMarkPinGap
/-! The finite pin approximation is uniform over all measurable internal
marks. The mark need not be a convex event (in particular no log-concavity
assumption is put on an endpoint cylinder). A single unmarked near-barrier
gap bounds the error for every mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

def interiorPath (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T : ℝ) (w : Ω) (s : ℝ) := J (interior T s) w

omit [IsProbabilityMeasure P] in
theorem marked_pin_factor
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {F : Set (ℝ → ℝ)} (hF : MeasurableSet F) (T d a b : ℝ) :
    let M := (interiorPath J T) ⁻¹' F
    P.real ((M ∩ finiteGrid J T d) ∩ whiteBox J T a b) =
      P.real (M ∩ finiteGrid J T d) * P.real (whiteBox J T a b) := by
  let U := {y : ℝ → ℝ | ∀ q : ℚ, y (grid T q) ≤ d * pinWall T (grid T q)}
  let W := {y : Bool → ℝ | ∀ i, y i ∈ Icc a b}
  have mu : MeasurableSet U := by
    simp only [U,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mw : MeasurableSet W := by
    simp only [W,ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((independent_endpoints law T).measure_inter_preimage_eq_mul
    (F ∩ U) W (hF.inter mu) mw)
  rw [ENNReal.toReal_mul] at H
  exact H

theorem marked_pin_cost
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {F : Set (ℝ → ℝ)} (hF : MeasurableSet F) {T ε : ℝ} (hT : 0 ≤ T) (he : 0≤ε)
    (hp : 0 < P.real (whiteBox J T 0 ε)) :
    let M := (interiorPath J T) ⁻¹' F
    let B := whiteBox J T 0 ε
    let e := P.real (M ∩ finiteGrid J T 0) - P.real ((M ∩ freeGrid J T) ∩ B) / P.real B
    0 ≤ e ∧ e ≤ pinMass P J T 0 - pinMass P J T (-ε) := by
  let M := (interiorPath J T) ⁻¹' F
  let B := whiteBox J T 0 ε
  have mm : MeasurableSet M := (Measurable.of_eval (fun s => eval_meas J (interior T s))) hF
  exact pin_gap_of_joint_factor mm hT he hp (fun d => marked_pin_factor law hF T d 0 ε)

#print axioms marked_pin_factor
#print axioms marked_pin_cost
end KiwiLean.R007.Gaussian
