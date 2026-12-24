import KiwiLean.R007.RawMarkedFactor
import KiwiLean.R007.PrivateCapWeight
import KiwiLean.R007.CuspStateDecode
import KiwiLean.R007.PinBoxes
/-! Raw-mark transfer on the literal hard interval: all remaining
conditional weights are fixed functions of the two observable flux states. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
private theorem integrate_mask {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (mA : MeasurableSet A) (f : Ω → ℝ≥0∞) :
    (∫⁻ w,A.indicator (fun _ => (1:ℝ≥0∞)) w*f w ∂P)= ∫⁻ w in A,f w ∂P := by
  rw [←lintegral_indicator mA]
  apply lintegral_congr;intro w
  by_cases h : w∈A <;> simp [h]

theorem raw_hard_cap_reduction {Ω L R : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T : ℝ} (ht : 0≤T) (u : L → Driving) (v : R → Driving)
    (hu : ∀ i,sheetSupported (Iic 0) (u i)) (hv : ∀ i,sheetSupported (Ioi T) (v i))
    (H : RawCap (L→ℝ)) (K : RawCap (R→ℝ)) :
    let l := fun w => fromPast (J (load 0) w) (J beginNoise w)
    let r := fun w => fromFuture (J (load T) w) (J (endNoise T) w)
    let X := sheetRead J (fun i => fluxResidual (u i) (pastFlux 0))
    let Y := sheetRead J (fun i => fluxResidual (v i) (endNoise T))
    (∫⁻ w in freeGrid J T,H.val (l w,X w)*K.val (r w,Y w) ∂P)=
      ∫⁻ w in freeGrid J T,(∫⁻ x,H.val (l w,x) ∂P.map X)*(∫⁻ y,K.val (r w,y) ∂P.map Y) ∂P := by
  intro l r X Y
  obtain ⟨q,hq⟩ := grid_end T
  let M := sheetRead J (cutArguments 0 T (grid T))
  let U := {z : SheetTrace | ∀ i : ℚ,z (.inl i)≤0}
  let W := U.indicator (fun _ => (1:ℝ≥0∞))
  have mu : MeasurableSet U := by
    simp only [U,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mw : Measurable W := measurable_const.indicator mu
  have mm : Measurable M := Measurable.of_eval (fun i => eval_meas J _)
  have mf : MeasurableSet (freeGrid J T) := mm mu
  have hM (w : Ω) : W (M w)=(freeGrid J T).indicator (fun _ => (1:ℝ≥0∞)) w := by
    by_cases h : M w ∈ U
    · exact (indicator_of_mem h (fun _ => (1:ℝ≥0∞))).trans
        (indicator_of_mem (show w∈freeGrid J T from h) (fun _ => (1:ℝ≥0∞))).symm
    · exact (indicator_of_notMem h (fun _ => (1:ℝ≥0∞))).trans
        (indicator_of_notMem (show w∉freeGrid J T from h) (fun _ => (1:ℝ≥0∞))).symm
  have lh (w : Ω) : traceLeft (M w)=l w := by
    change fromPast (J (load (grid T 0)) w) (J beginNoise w)=fromPast (J (load 0) w) (J beginNoise w)
    rw [grid_zero ht]
  have rh (w : Ω) : traceRight q (M w)=r w := by
    change fromFuture (J (load (grid T q)) w) (J (endNoise T) w)=fromFuture (J (load T) w) (J (endNoise T) w)
    rw [hq]
  have E := raw_marked_factor law ht (grid T) (grid_mem ht) u v hu hv W traceLeft (traceRight q) H.val K.val
    mw traceLeft_meas (traceRight_meas q) H.property.1 K.property.1
  let : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval (fun i => eval_meas J _)).aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval (fun i => eval_meas J _)).aemeasurable).2 inferInstance
  let phi := fun m : SheetTrace => W m*((∫⁻ x,H.val (traceLeft m,x) ∂P.map X)*
    (∫⁻ y,K.val (traceRight q m,y) ∂P.map Y))
  have mphi : Measurable phi := mw.mul ((H.property.1.lintegral_prod_right'.comp traceLeft_meas).mul
    (K.property.1.lintegral_prod_right'.comp (traceRight_meas q)))
  change (∫⁻ w,W (M w)*(H.val (traceLeft (M w),X w)*K.val (traceRight q (M w),Y w)) ∂P)=∫⁻ m,phi m ∂P.map M at E
  rw [lintegral_map mphi mm] at E
  dsimp only [phi] at E
  simp_rw [hM,lh,rh] at E
  simpa only [integrate_mask mf] using E
#print axioms raw_hard_cap_reduction
end KiwiLean.R007.Gaussian
