import KiwiLean.R007.PhysicalLogPacketIdentity
/-! Identical full physical/log law even after the honest wall restriction:
all integer physical increments and all continuum probes can be used
jointly. This bridges original quadrature and thermal path prices to the
same surviving white sheet on which the two wing samplers run. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open scoped ENNReal

theorem retained_joint_physical_log {Ω Ω' ι:Type}[MeasurableSpace Ω][MeasurableSpace Ω'][Countable ι]
    {P:Measure Ω}[IsProbabilityMeasure P]{Q:Measure Ω'}[IsProbabilityMeasure Q]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}{I:Driving→ₗᵢ[ℝ]Lp ℝ 2 Q}
    (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (ilaw:∀ u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    (T:ℝ)(t k:ι→ℝ)(S:Set ((ℕ⊕ℝ)→ℝ))(sm:MeasurableSet S):
    let X:=fun (w:Ω)(j:ℕ⊕ℝ)=>J (Sum.elim unitCellLoad (physicalLoad T) j) w
    let Y:=fun (w:Ω')(j:ℕ⊕ℝ)=>I (Sum.elim logCell (interior T) j) w
    let A:={w|∀i,J (physicalLoad T (t i)) w≤k i}
    let A':={w|∀i,I (interior T (t i)) w≤k i}
    P.real A=Q.real A' ∧ (P.restrict A).real (X ⁻¹' S)=(Q.restrict A').real (Y ⁻¹' S):=by
  intro X Y A A'
  let H:=physical_log_joint_cells_and_survival law ilaw T
  let E:Set ((ℕ⊕ℝ)→ℝ):={x|∀i,x (.inr (t i))≤k i}
  have me:MeasurableSet E:=by
    simp only [E,ofPred_forall]
    exact MeasurableSet.iInter (fun i=>measurableSet_le
      (measurable_pi_apply (X:=fun _:ℕ⊕ℝ=>ℝ) (Sum.inr (t i))) measurable_const)
  have Xm:Measurable X:=Measurable.of_eval (fun _=>eval_meas J _)
  have Ym:Measurable Y:=Measurable.of_eval (fun _=>eval_meas I _)
  constructor
  · exact congrArg ENNReal.toReal (H.measure_mem_eq me)
  · rw [measureReal_restrict_apply (Xm sm),measureReal_restrict_apply (Ym sm)]
    exact congrArg ENNReal.toReal (H.measure_mem_eq (sm.inter me))
#print axioms retained_joint_physical_log
end KiwiLean.R007.Gaussian
