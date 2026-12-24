import KiwiLean.R007.ArbitraryPinnedEvent
import KiwiLean.R007.ShiftedCapEvent
/-! A fixed-width, fixed-window proxy in the actual white-noise representation:
not a hypothetical OU cap hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal Topology

def whiteCapProxy {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))
    (L D η e S : ℝ) : Set Ω :=
  {w | ∀i,J (load (capTime L S i)) w ≤ capThreshold L D η i} ∩ whiteBox J (L+S+L) 0 e

theorem white_cap_is_causal {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) {L S : ℝ} (hL : 0≤L) (hS : 0≤S) (D η e : ℝ) :
    P.real (whiteCapProxy J L D η e S) = Q.real (twoSoftCaps (state I hidden) L D η e S) :=
  (equal_pinned_monitors law law' (add_nonneg (add_nonneg hL hS) hL)
    (capTime L S) (capThreshold L D η) (cap_time_mem hL hS) e).trans
     (shifted_cap_event (state_stationary law' hidden) L S D η e)

#print axioms white_cap_is_causal
end KiwiLean.R007.Gaussian
