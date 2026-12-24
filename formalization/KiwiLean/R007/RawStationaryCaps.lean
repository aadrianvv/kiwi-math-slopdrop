import KiwiLean.R007.RawHardCapReduction
import KiwiLean.R007.RawWeightLimit
import KiwiLean.R007.ShiftedWhiteSupport
/-! Genuine rank-one endpoint asymptotics even for arbitrary bounded marks
of raw white-noise sheets. The right sheet is physically translated as the
window grows; the two one-sided limit functionals are time-independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem stationary_raw_cap_prefactors {Ω L R : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (u : L → Driving) (v : R → Driving)
    (hu : ∀ i,sheetSupported (Iic 0) (u i)) (hv : ∀ i,sheetSupported (Ioi 0) (v i)) :
    let l := fun w => fromPast (J (load 0) w) (J beginNoise w)
    let r := fun t w => fromFuture (J (load t) w) (J (endNoise t) w)
    let X := sheetRead J (fun i => fluxResidual (u i) (pastFlux 0))
    let Y := fun t => sheetRead J (fun i => fluxResidual (whiteShift t (v i)) (endNoise t))
    ∃ (θ : ℝ) (left : RawCap (L→ℝ) → ℝ) (right : RawCap (R→ℝ) → ℝ),0≤θ ∧
      ∀ H K,Tendsto (fun t => exp (θ*t) *
        (∫⁻ w in freeGrid J t,H.val (l w,X w)*K.val (r t w,Y t w) ∂P).toReal)
        atTop (𝓝 (right K*left H)) := by
  intro l r X Y
  let V := sheetRead J (fun i => fluxResidual (v i) (endNoise 0))
  let μ := P.map X
  let κ := P.map V
  have mx : Measurable X := Measurable.of_eval (fun _ => eval_meas J _)
  have mv : Measurable V := Measurable.of_eval (fun _ => eval_meas J _)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff mv.aemeasurable).2 inferInstance
  obtain ⟨θ,left,right,hθ,lim⟩ := white_endpoint_prefactors law
  refine ⟨θ,(fun H => left (privateCap μ H)),(fun K => right (privateCap κ K)),hθ,?_⟩
  intro H K
  apply (lim (privateCap μ H) (privateCap κ K)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have E := raw_hard_cap_reduction law ht u (fun i => whiteShift t (v i)) hu
    (fun i => shifted_future_support (hv i) t) H K
  change (∫⁻ w in freeGrid J t,H.val (l w,X w)*K.val (r t w,Y t w) ∂P)=
    ∫⁻ w in freeGrid J t,(∫⁻ x,H.val (l w,x) ∂μ)*(∫⁻ y,K.val (r t w,y) ∂P.map (Y t)) ∂P at E
  have same : P.map (Y t)=κ := translated_residual_law law v t
  rw [same] at E
  simp_rw [privateCap_value μ H,privateCap_value κ K] at E
  exact congrArg (fun z : ℝ≥0∞ => exp (θ*t)*z.toReal) E.symm
#print axioms stationary_raw_cap_prefactors
end KiwiLean.R007.Gaussian
