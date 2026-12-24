import KiwiLean.R007.MarkedWhiteCutLaw
import KiwiLean.R007.WhiteCapProduct
/-! Fubini applied to the actual white-noise coordinate families. Its
two endpoint cap weights may be arbitrary nonnegative measurable functions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem raw_marked_factor {Ω I L R B C : Type} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace C]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {a b : ℝ} (ab : a≤b) (t : I → ℝ) (ht : ∀ i, t i∈Icc a b)
    (u : L → Driving) (v : R → Driving)
    (hu : ∀ i, sheetSupported (Iic a) (u i)) (hv : ∀ i, sheetSupported (Ioi b) (v i))
    (W : ((I⊕Bool)→ℝ) → ℝ≥0∞) (l : ((I⊕Bool)→ℝ) → B) (r : ((I⊕Bool)→ℝ) → C)
    (H : B×(L→ℝ) → ℝ≥0∞) (K : C×(R→ℝ) → ℝ≥0∞)
    (mW : Measurable W) (ml : Measurable l) (mr : Measurable r) (mH : Measurable H) (mK : Measurable K) :
    let M := sheetRead J (cutArguments a b t)
    let X := sheetRead J (fun i => fluxResidual (u i) (pastFlux a))
    let Y := sheetRead J (fun i => fluxResidual (v i) (endNoise b))
    (∫⁻ w, W (M w)*(H (l (M w),X w)*K (r (M w),Y w)) ∂P) =
      ∫⁻ m, W m*((∫⁻ x, H (l m,x) ∂P.map X)*(∫⁻ y, K (r m,y) ∂P.map Y)) ∂P.map M := by
  intro M X Y
  have meas {ι : Type} (z : ι → Driving) : Measurable (sheetRead J z) :=
    Measurable.of_eval (fun i => eval_meas J _)
  have mx : Measurable X := meas _
  have my : Measurable Y := meas _
  have mm : Measurable M := meas _
  let ν := P.map M
  let μ := P.map X
  let κ := P.map Y
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff my.aemeasurable).2 inferInstance
  let φ := fun z : ((I⊕Bool)→ℝ)×((L→ℝ)×(R→ℝ)) => W z.1 * (H (l z.1,z.2.1)*K (r z.1,z.2.2))
  have mφ : Measurable φ := (mW.comp measurable_fst).mul
    ((mH.comp ((ml.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).mul
     (mK.comp ((mr.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have joint := marked_white_cut_law law ab t ht u v hu hv
  calc
    _ = ∫⁻ z, φ z ∂P.map (fun w => (M w,X w,Y w)) :=
         (lintegral_map mφ (mm.prodMk (mx.prodMk my))).symm
    _ = ∫⁻ z, φ z ∂ν.prod (μ.prod κ) := by rw [joint]
    _ = _ := private_cap_factor μ ν κ W l r H K mW ml mr mH mK
#print axioms raw_marked_factor
end KiwiLean.R007.Gaussian
