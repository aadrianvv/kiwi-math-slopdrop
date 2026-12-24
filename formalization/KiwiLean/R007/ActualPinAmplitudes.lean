import KiwiLean.R007.FiniteReferencePrefactor
import KiwiLean.R007.AllPinLevels
import KiwiLean.R007.PinAmplitudeRegularity
/-! A single exponent and a positive, log-concave, continuous response
function for the actual finite white window, including every convergent
time-dependent signed boundary displacement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_pin_amplitudes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ (θ : ℝ) (C : ℝ → ℝ), 0≤θ ∧ (∀ d,0<C d) ∧ Monotone C ∧
      ConcaveOn ℝ univ (log ∘ C) ∧ Continuous C ∧
      ∀ {D : ℝ → ℝ} {d : ℝ}, Tendsto D atTop (𝓝 d) →
         Tendsto (fun t => exp (θ*t)*pinMass P J t (D t)) atTop (𝓝 (C d)) := by
  obtain ⟨Ω',m,P',hP',J',L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,hθ,R⟩ := white_rectangle_prefactor law L'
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
  obtain ⟨C,pos,mon,h,pl⟩ := all_pin_prefactors (a:=a) (F:=pinMass P J) (B:=B)
    (fun _ => exp_pos _) (pinMass_mono J) P₁ sa R
  obtain ⟨conc,cont⟩ := pin_amplitude_continuous pos pl
  refine ⟨θ,C,hθ,pos,mon,conc,cont,?_⟩
  intro D d hd
  exact moving_pin_limit cont (Eventually.of_forall (fun t => fun _ _ hab =>
    mul_le_mul_of_nonneg_left (pinMass_mono J t hab) (exp_pos (θ*t)).le)) h hd
#print axioms actual_pin_amplitudes
end KiwiLean.R007.Gaussian
