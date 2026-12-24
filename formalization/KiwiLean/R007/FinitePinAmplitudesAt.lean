import KiwiLean.R007.PinStability
import KiwiLean.R007.PricedPinBox
import KiwiLean.R007.AllPinLevels
import KiwiLean.R007.PinAmplitudeRegularity
/-! Uniform signed-pin response from the exact family of moving endpoint rectangles. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_pin_amplitudes_from_boxes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (boxes : ∃ θ : ℝ, 0≤θ ∧ ∀ l r : ℝ, l<r → ∃ z : ℝ, 0<z ∧
       Tendsto (fun t => exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r) atTop (𝓝 z)) :
    ∃ (θ : ℝ) (C : ℝ → ℝ), 0≤θ ∧ (∀ d,0<C d) ∧ Monotone C ∧
      ConcaveOn ℝ univ (log ∘ C) ∧ Continuous C ∧
      ∀ {D : ℝ → ℝ} {d : ℝ}, Tendsto D atTop (𝓝 d) →
         Tendsto (fun t => exp (θ*t)*pinMass P J t (D t)) atTop (𝓝 (C d)) := by
  obtain ⟨θ,hθ,R⟩ := boxes
  let a := fun t => exp (θ*t)
  let B := fun l r t => a t * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r
  have P₁ (t x y u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
      pinMass P J t x ^ u * pinMass P J t y ^ (1-u) ≤ pinMass P J t (u*x+(1-u)*y) :=
    pinMass_pl law t hu (sub_nonneg.mpr hu') (by ring) x y
  have sa (l r : ℝ) (h : l<r) : ∀ᶠ t in atTop, a t * pinMass P J t (-r) ≤ B l r t ∧
        B l r t ≤ a t * pinMass P J t (-l) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact priced_pin_box law ht θ l r h
  obtain ⟨C,pos,mon,h,pl⟩ := all_pin_prefactors (a:=a) (F:=pinMass P J) (B:=B)
    (fun _ => exp_pos _) (pinMass_mono J) P₁ sa R
  obtain ⟨conc,cont⟩ := pin_amplitude_continuous pos pl
  refine ⟨θ,C,hθ,pos,mon,conc,cont,?_⟩
  intro D d hd
  exact moving_pin_limit (F:=fun t x => a t*pinMass P J t x) cont (Eventually.of_forall (fun t => fun _ _ hab =>
    mul_le_mul_of_nonneg_left (pinMass_mono J t hab) (exp_pos (θ*t)).le)) h hd
#print axioms finite_pin_amplitudes_from_boxes
end KiwiLean.R007.Gaussian
