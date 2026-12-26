import KiwiLean.R007.MarkedPinnedWhiteCap
import KiwiLean.R007.SoftMarkedPairCore
/-! Product limits for the two fixed cap marks. The two amplitudes are
actual functions of the individual tests, not four unrelated constants. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Moving
open scoped ENNReal Topology

def HasSoftRectangleLimits {Ω:Type} [MeasurableSpace Ω] (P:Measure Ω)
    (J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (θ:ℝ):Prop:=
  ∀ L:ℝ,0≤L→∀ D η e:ℝ,∀{ι κ:Type} [Countable κ],∀ (l:ι→Iic (0:ℝ)) (r:κ→ℝ),
    (∀ i,-L≤(l i:ℝ))→(∀ j,r j∈Icc 0 L)→
    ∃ (f:Set (ι→ℝ)→ℝ) (g:Set (κ→ℝ)→ℝ),∀ A B,MeasurableSet A→MeasurableSet B→
    Tendsto (fun S=>exp (θ*S)*P.real (markedWhiteCap J L S D η e l r A B)) atTop (𝓝 (g B*f A))

theorem white_rectangles_of_marked_pair {Ω Ω':Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P:Measure Ω} {Q:Measure Ω'} {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (law':∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    {θ:ℝ} {left right:Set Ω'→ℝ} (H:SoftMarkedPair Q (state I hidden) θ left right):
    HasSoftRectangleLimits P J θ:=by
  intro L hL D η e ι κ _ l r hl hr
  let Z:=state I hidden
  let f:=fun A=>left (prior Z 0 ⁻¹' (leftSoftCap L hL D η e∩pastPositionMark l A))
  let g:=fun B=>right (afterMark Z (rightWindowTime L) 0 (rightSoftCap L D η e)∩afterMark Z r 0 (futurePositionMark B))
  refine ⟨f,g,?_⟩
  intro A B ma mb
  have E:=H L hL D η e (past_position_mark_meas l ma) r (fun j=>(hr j).1) (future_position_mark_meas mb)
  apply E.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  rw [marked_pinned_white_cap law law' hL hS D η e l r hl hr A B ma mb]
#print axioms white_rectangles_of_marked_pair
end KiwiLean.R007.Gaussian
