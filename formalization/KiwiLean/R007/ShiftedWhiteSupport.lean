import KiwiLean.R007.RawWhiteTranslation
import KiwiLean.R007.WhiteCutSupport
import KiwiLean.R007.WhiteSheetProduct
/-! Relative right cap tests remain in the correct half sheet. The residual
marginal law is invariant even though that half sheet moves with T. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
theorem shifted_future_support {v : Driving} (hv : sheetSupported (Ioi 0) v) (c : ℝ) :
    sheetSupported (Ioi c) (whiteShift c v) := by
  let f := fun y : ℝ => y+(-c)
  have pres : MeasurePreserving f volume volume := measurePreserving_add_right volume (-c)
  have e : ⇑(whiteShift c v)=ᵐ[volume] v ∘ f := Lp.coeFn_compMeasurePreserving _ pres
  filter_upwards [e,pres.quasiMeasurePreserving.ae hv] with y eq h n
  exact eq.trans (h (show f y∉Ioi (0:ℝ) from by
    change ¬0<y+(-c);have := le_of_not_gt n;linarith))

theorem translated_residual_law {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (v : ι → Driving) (c : ℝ) :
    P.map (sheetRead J (fun i => fluxResidual (whiteShift c (v i)) (endNoise c))) =
    P.map (sheetRead J (fun i => fluxResidual (v i) (endNoise 0))) := by
  have E := (translated_raw_law law (fun i => fluxResidual (v i) (endNoise 0)) c).map_eq
  simpa only [sheetRead,shifted_residual,shifted_future_flux] using E
#print axioms shifted_future_support
#print axioms translated_residual_law
end KiwiLean.R007.Gaussian
