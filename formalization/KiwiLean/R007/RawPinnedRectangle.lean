import KiwiLean.R007.RawMarkedCapLocations
import KiwiLean.R007.WhiteMarkedRectangle
/-! There is one pair of rank-one factor functions for all four choices of whether
to test either genuine compact raw white endpoint. The tested sets may have mass zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal Topology
theorem pinned_raw_rectangles {Ω α β:Type} [MeasurableSpace Ω] [Countable α] [Countable β]
    {P:Measure Ω} (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) {θ:ℝ} (lim:HasSoftRectangleLimits P J θ)
    {R L:ℝ} (hL:0≤L) (h:R≤L) (u:α→Gaussian.Driving) (v:β→Gaussian.Driving)
    (hu:∀ j,u j∈(Submodule.span ℝ (compactCells 0 R)).topologicalClosure)
    (hv:∀ j,v j∈(Submodule.span ℝ (compactCells 0 R)).topologicalClosure)
    {A:Set (α→ℝ)} {B:Set (β→ℝ)} (ma:MeasurableSet A) (mb:MeasurableSet B) (D η e:ℝ):
    ∃ f g:Bool→ℝ,∀i j,
    Tendsto (fun S=>exp (θ*S)*P.real (rawPinCap J R L S D η e u v (optionalRaw i A) (optionalRaw j B)))
      atTop (𝓝 (g j*f i)):=by
  obtain ⟨V,G,vct,mg,lv⟩:=stationary_raw_end_mark J u hu ma
  obtain ⟨W,H,wct,mh,rw'⟩:=stationary_raw_end_mark J v hv mb
  let _:Countable W:=wct.to_subtype
  obtain ⟨f,g,fg⟩:=lim L hL D η e (leftRawTimes h V) (rightRawTimes L W)
    (left_raw_time_bound h V) (right_raw_time_bound h W)
  refine ⟨fun i=>f (optionalRaw i G),fun j=>g (optionalRaw j H),?_⟩
  intro i j
  apply (fg _ _ (optional_raw_meas mg i) (optional_raw_meas mh j)).congr'
  apply Eventually.of_forall;intro S
  exact congrArg (fun z:ℝ=>exp (θ*S)*z) (raw_pinned_locations J h S D η e u v _ _
    (raw_record_optional (lv 0) i) (raw_record_optional (rw' (L+S+L-R)) j)).symm
#print axioms pinned_raw_rectangles
end KiwiLean.R007.Gaussian
