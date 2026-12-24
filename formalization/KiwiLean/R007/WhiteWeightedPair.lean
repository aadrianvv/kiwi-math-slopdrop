import KiwiLean.R007.PinIdentification
import KiwiLean.R007.CuspStateDecode
import KiwiLean.R007.PinBoxes
/-! Exact equality of hard-killed expectations of arbitrary endpoint
weights, in the noncausal white sheet and in the causal Markov realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem equal_weighted_readout {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u,HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {T : ℝ} (ht : 0≤T) {F : State → State → ℝ≥0∞} (mF : Measurable (Function.uncurry F)) :
    let Z := state J' hidden
    (∫⁻ w in freeGrid J T,F (fromPast (J (load 0) w) (J beginNoise w))
      (fromFuture (J (load T) w) (J (endNoise T) w)) ∂P) =
    ∫⁻ w in window Z readout (grid T) 0,F (Z 0 w) (Z T w) ∂P' := by
  let Z := state J' hidden
  obtain ⟨q,hq⟩ := grid_end T
  let U := {z : SheetTrace | ∀ i : ℚ,z (.inl i)≤0}
  let phi := U.indicator (fun z => F (traceLeft z) (traceRight q z))
  have mu : MeasurableSet U := by
    simp only [U,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mp : Measurable phi := (mF.comp (traceLeft_meas.prodMk (traceRight_meas q))).indicator mu
  have mf : MeasurableSet (freeGrid J T) := by
    simp only [freeGrid,ofPred_forall];exact MeasurableSet.iInter fun i => measurableSet_le (eval_meas J _) measurable_const
  have mw := window_meas (state_meas J' hidden) (measurable_pi_apply (0:Fin 2)) (grid T) 0
  let W := fun (w : Ω) (i : ℚ⊕Bool) => J (whiteFamily T i) w
  let V := fun (w : Ω') (i : ℚ⊕Bool) => J' (causalFamily T i) w
  have E := ((white_causal_joint_law law law' ht).comp mp).lintegral_eq
  rw [←lintegral_indicator mf,←lintegral_indicator mw]
  refine Eq.trans (b:=∫⁻ w,phi (W w) ∂P) ?_ (E.trans ?_)
  · apply lintegral_congr
    intro w
    by_cases h : w∈freeGrid J T
    · rw [indicator_of_mem h];dsimp only [phi];rw [indicator_of_mem (show W w∈U from h)]
      change F _ _ = F (fromPast (J (load (grid T 0)) w) (J beginNoise w))
        (fromFuture (J (load (grid T q)) w) (J (endNoise T) w))
      rw [grid_zero ht,hq]
    · rw [indicator_of_notMem h];dsimp only [phi];rw [indicator_of_notMem (show W w∉U from h)]
  · apply lintegral_congr_ae
    filter_upwards [causal_decoded J' ht hq] with w dec
    change phi (V w) = _
    have same : V w∈U ↔ w∈window Z readout (grid T) 0 := by
      change (∀ i : ℚ,J' ((hidden 0).load (grid T i)) w ≤ 0) ↔
        (∀ i : ℚ,J' ((hidden 0).load (0+grid T i)) w ≤ 0)
      simp only [zero_add]
    by_cases h : V w∈U
    · dsimp only [phi];rw [indicator_of_mem h,indicator_of_mem (same.mp h),dec.1,dec.2]
    · dsimp only [phi];rw [indicator_of_notMem h,indicator_of_notMem (mt same.mpr h)]
#print axioms equal_weighted_readout
end KiwiLean.R007.Gaussian
