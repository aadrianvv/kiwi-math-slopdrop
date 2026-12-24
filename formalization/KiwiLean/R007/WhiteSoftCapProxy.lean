import KiwiLean.R007.ArbitraryPinnedEvent
import KiwiLean.R007.ShiftedCapEvent
import KiwiLean.R007.ActualSoftCapProxy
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

theorem white_soft_cap_proxy {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    ∃θ : ℝ,0≤θ ∧ ∀L : ℝ,0≤L → ∀D η e : ℝ,∃d : ℝ,0≤d ∧
      Tendsto (fun S=>exp (θ*S)*P.real (whiteCapProxy J L D η e S)) atTop (𝓝 d) := by
  obtain ⟨θ,hθ,H⟩ := fixed_soft_cap_proxy law'
  refine ⟨θ,hθ,?_⟩;intro L hL D η e
  obtain ⟨d,hd,K⟩:=H L hL D η e
  refine ⟨d,hd,K.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  rw [white_cap_is_causal law law' hL hS]
#print axioms white_cap_is_causal
#print axioms white_soft_cap_proxy
end KiwiLean.R007.Gaussian
