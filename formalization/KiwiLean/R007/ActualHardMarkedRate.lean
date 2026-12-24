import KiwiLean.R007.WhiteMarkedRectangle
import KiwiLean.R007.ChosenMarkPrefactors
import KiwiLean.R007.ChosenPerronRectangles
import KiwiLean.R007.PinRectangleComparison
import KiwiLean.R007.FinitePinTransfer
/-! The exact same killed process sets the finite hard-window decay rate
and the rank-one marked fixed-cap amplitudes. Both uses of its exponent are
coupled explicitly, even when one or both marks have zero limiting mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem actual_hard_marked_rate {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃ θ C:ℝ,0≤θ ∧ 0<C ∧
    Tendsto (fun t=>exp (θ*t)*P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
    HasSoftRectangleLimits P J θ:=by
  obtain ⟨Ω',m,Q,hQ,I,L'⟩:=exists_family KiwiLean.P4a.Driving
  obtain ⟨T,K,θ,δ,A,f,g,h,hk,hl⟩:=causal_killed_asymptotic L'
  have boxes:=white_rectangle_prefactor_at law L' (chosen_perron_rectangles h hk hl)
  obtain ⟨C,cpos,chard⟩:=finite_reference_prefactor_at law boxes
  obtain ⟨al,ar,H⟩:=chosen_mark_prefactors L' h hk hl
  exact ⟨θ,C,h.rate,cpos,chard,white_rectangles_of_marked_pair law L'
    (soft_marked_pair_of_past_future Q (state I hidden) θ al ar H)⟩
end KiwiLean.R007.Gaussian
