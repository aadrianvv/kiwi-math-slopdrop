import KiwiLean.R007.PinStability
import KiwiLean.R007.PinRectangleLimit
import KiwiLean.R007.ExteriorBoxMass
import KiwiLean.R007.PinSandwich
/-! Remove the independent padding from the stationary Gaussian moving
average. The resulting limit is for the literal white-noise integral over
[0,T], not the full-line field restricted to this interval or a logarithmic
decay rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_prefactor_at {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {θ : ℝ}
    (R : ∀ l r : ℝ, l < r → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ Tendsto (fun t => exp (θ*t) *
      P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C) := by
  let a := fun t => exp (θ*t)
  let B := fun l r t => a t * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r
  have P₁ (t x y u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      pinMass P J t x ^ u * pinMass P J t y ^ (1-u) ≤ pinMass P J t (u*x+(1-u)*y) :=
    pinMass_pl law t hu (sub_nonneg.mpr hu') (by ring) x y
  have sa (l r : ℝ) (h : l<r) : ∀ᶠ t in atTop, a t * pinMass P J t (-r) ≤ B l r t ∧
        B l r t ≤ a t * pinMass P J t (-l) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have H := pin_box_sandwich law ht l r
    rw [white_box_mass law ht] at H
    rcases H with ⟨L,U⟩
    have lb := mul_le_mul_of_nonneg_left L (exp_pos (θ*t)).le
    have ub := mul_le_mul_of_nonneg_left U (exp_pos (θ*t)).le
    refine ⟨(le_div_iff₀ (independentPinMass_pos h)).mpr ?_, (div_le_iff₀ (independentPinMass_pos h)).mpr ?_⟩
    · simpa only [a,mul_assoc,pinMass,finiteGrid,boxWall,pinWall] using lb
    · simpa only [a,mul_assoc,pinMass,finiteGrid,boxWall,pinWall] using ub
  obtain ⟨C,hC,H⟩ := rectangle_prefactor_transfer (a:=a) (F:=pinMass P J) (B:=B) (fun _ => exp_pos _)
    (pinMass_mono J) P₁ sa R
  refine ⟨C,hC,?_⟩
  simpa only [a,pinMass,zero_mul] using H

#print axioms finite_reference_prefactor_at
end KiwiLean.R007.Gaussian
