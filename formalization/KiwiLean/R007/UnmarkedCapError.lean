import KiwiLean.R007.RawSoftPinEstimate
import KiwiLean.R007.WhiteSoftCapProxy
import KiwiLean.R007.SoftCapApproximation
/-! Removal of a true exterior Gaussian box costs only O(e) times full
finite-cap survival, uniformly in both left and right cap widths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem unmarked_cap_error {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ c:ℝ,0≤c ∧ ∀ {L S D η e : ℝ}, 0≤L → 0≤S → 0≤D → 1≤L+S+L → 0<e → e≤1/2 →
       let z := cappedMass P J L S D η;let a := P.real (whiteCapProxy J L D η e S)/independentPinMass 0 e
       0≤z-a ∧ z-a≤c*e*z := by
  obtain ⟨c,hc,H⟩:=raw_soft_pin_cost law
  refine ⟨c,hc,?_⟩;intro L S D η e hL hS hD hT he he'
  let u := fun i : Empty => (nomatch i : Gaussian.Driving)
  have su : ∀i,sheetSupported (Ioc 0 (L+S+L)) (u i) := fun i => nomatch i
  have K:=H hT he he' (capTime L S) (capThreshold L D η) (cap_time_mem hL hS)
    (cap_threshold_nonneg hD) u su (measurableSet_univ : MeasurableSet (univ : Set (Empty→ℝ)))
  simpa only [Set.preimage_univ,Set.univ_inter,white_box_mass law (add_nonneg (add_nonneg hL hS) hL) 0 e,
    cappedMass,whiteCapProxy] using K
#print axioms unmarked_cap_error
end KiwiLean.R007.Gaussian
