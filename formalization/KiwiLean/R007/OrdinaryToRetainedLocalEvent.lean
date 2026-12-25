import KiwiLean.R007.ActualPairPacketBill
import KiwiLean.R007.DecodedRareTail
/-! Read relative local prices directly on the original sheet, for any Borel
statistic of any countable family of actual white loadings in one unit.
There is no need to identify the marginal distribution of the boundary
exports, and the survival event may use arbitrarily many other tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem retained_local_white_event {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{ι κ:Type}[Countable ι](w:PriceWindow ι κ)
      (S:Set (κ→ℝ)),MeasurableSet S→
      let F:={(z:Ω)|(fun i=>J (w.u i) z)∈S}
      (P.restrict (w.accept J)).real F≤P.real (w.accept J)*C*Real.sqrt (P.real F):=by
  obtain ⟨K,kf,bill⟩:=single_price_window law
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩;intro ι κ _ w S sm F
  let g:=fun (x:(κ⊕(ι⊕Bool))→ℝ)(i:κ)=>x (Sum.inl i)
  have gm:Measurable g:=Measurable.of_eval (fun i=>measurable_pi_apply (X:=fun _:κ⊕(ι⊕Bool)=>ℝ) (Sum.inl i))
  have lm:Measurable (w.packet J):=Measurable.of_eval (fun i=>eval_meas J _)
  let A:=w.accept J
  let E:=g ⁻¹' S
  have Emeas:MeasurableSet E:=gm sm
  let _ : IsFiniteMeasure (w.kept J):=by dsimp only [PriceWindow.kept];infer_instance
  let _ : IsFiniteMeasure (w.law J):=by dsimp only [PriceWindow.law];infer_instance
  have B:=packet_bill_event (ENNReal.mul_ne_top (measure_ne_top P _) kf) (bill w) E Emeas
  have read:(w.packet J) ⁻¹' E=F:=rfl
  change (((P.restrict A).map (w.packet J)) E).toReal≤_ *((P.map (w.packet J) E).toReal).sqrt at B
  rw [Measure.map_apply lm Emeas,Measure.map_apply lm Emeas,read,ENNReal.toReal_mul] at B
  exact B
#print axioms retained_local_white_event
end KiwiLean.R007.Gaussian
