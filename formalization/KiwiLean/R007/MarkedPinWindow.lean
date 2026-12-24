import KiwiLean.R007.ActualPinAmplitudes
import KiwiLean.R007.FiniteMarkedPinGap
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

/-- On the genuine survival scale a shrinking positive pin box has vanishing
absolute effect, even when both the box width AND the bounded endpoint mark
vary arbitrarily with the growing horizon. The scale is not free: it has a
strictly positive limit for the original unpadded hard window. -/
theorem moving_marked_pin_cost
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0≤θ ∧ 0<C ∧
      Tendsto (fun t => exp (θ*t)*pinMass P J t 0) atTop (𝓝 C) ∧
      ∀ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) → (∀ᶠ t in atTop,0<e t) →
      ∀ F : ℝ → Set (ℝ → ℝ), (∀ t, MeasurableSet (F t)) →
      Tendsto (fun t =>
        let M := (interiorPath J t) ⁻¹' F t
        let B := whiteBox J t 0 (e t)
        exp (θ*t)*(P.real (M ∩ finiteGrid J t 0)-P.real ((M ∩ freeGrid J t) ∩ B)/P.real B))
        atTop (𝓝 0) := by
  obtain ⟨θ,C,htheta,pos,_,_,_,limits⟩ := actual_pin_amplitudes law
  have H := limits (D:=fun _ => (0:ℝ)) tendsto_const_nhds
  refine ⟨θ,C 0,htheta,pos 0,H,?_⟩
  intro e he hm F mF
  have hn : Tendsto (fun t => -(e t)) atTop (𝓝 0) := by simpa only [neg_zero] using he.neg
  have gap : Tendsto (fun t => exp (θ*t)*(pinMass P J t 0-pinMass P J t (-(e t)))) atTop (𝓝 0) := by
    simpa only [mul_sub,sub_self] using H.sub (limits hn)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds gap
  · filter_upwards [eventually_ge_atTop (0:ℝ),hm] with t ht et
    have pb : 0 < P.real (whiteBox J t 0 (e t)) := (white_box_mass law ht 0 (e t)).symm ▸ independentPinMass_pos et
    exact mul_nonneg (exp_pos _).le (marked_pin_cost law (mF t) ht et.le pb).1
  · filter_upwards [eventually_ge_atTop (0:ℝ),hm] with t ht et
    have pb : 0 < P.real (whiteBox J t 0 (e t)) := (white_box_mass law ht 0 (e t)).symm ▸ independentPinMass_pos et
    exact mul_le_mul_of_nonneg_left (marked_pin_cost law (mF t) ht et.le pb).2 (exp_pos _).le
end KiwiLean.R007.Gaussian
