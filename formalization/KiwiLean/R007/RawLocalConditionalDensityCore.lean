import KiwiLean.R007.PacketReplacementEnvelope
import KiwiLean.R007.PacketTestLaw
import KiwiLean.R007.LocalResampling
import KiwiLean.R007.RawPacketBudget
/-! Explicit absolute continuity bound for all local marks of the actual
finite Gaussian reference, under arbitrarily long survival. No bare
conditional-law statement or assumed comparison measure appears. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem raw_local_density_of_section {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (price:∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let _L:=sheetRead J (packetArgs t u a b);let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
    ∀x:((κ⊕(ι⊕Bool))→ℝ),(P.map R).real (Prod.mk x ⁻¹' packetTest t a b k)≤
      B*(1+exp (1/2)*packetRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i}) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T a b:ℝ},1≤T → 0≤a → a≤b → b≤T → b≤a+1 →
    ∀{ι κ:Type} [Countable ι] (t k:ι→ℝ) (u:κ→Driving), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    (∀i,sheetSupported (Ioc a b) (u i)) →
    let L:=sheetRead J (packetArgs t u a b)
    let A:= {w|∀i,J (interior T (t i)) w≤k i}
    ∀ S:Set ((κ⊕(ι⊕Bool))→ℝ),MeasurableSet S →
      P ((L ⁻¹' S) ∩ A) ≤ (∫⁻x in S,ENNReal.ofReal (B*(1+exp (1/2)*packetRadius x)^α) ∂P.map L)*P A := by
  obtain ⟨B,α,bp,ap,G⟩:=price
  refine ⟨B,α,bp,ap,?_⟩
  intro T a b hT ha hab hb width ι κ _ t k u ht hk hu L A S mS
  let R:=sheetRead J (fun i=>outsidePacket T a b (t i))
  let μ:=P.map L;let ν:=P.map R
  have ml:Measurable L:=Measurable.of_eval (fun _=>eval_meas J _)
  have mr:Measurable R:=Measurable.of_eval (fun _=>eval_meas J _)
  have : IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff mr.aemeasurable).2 inferInstance
  let E:=@packetTest ι κ t a b k
  let weight:=fun x:((κ⊕(ι⊕Bool))→ℝ)=>B*(1+exp (1/2)*packetRadius x)^α
  have wp (x):0≤weight x:=by apply mul_nonneg bp.le;apply Real.rpow_nonneg;dsimp [packetRadius];positivity
  have prob (S:Set ((κ⊕(ι⊕Bool))→ℝ)) (m:MeasurableSet S):P ((L ⁻¹' S)∩A)=(μ.prod ν) ((Prod.fst ⁻¹' S)∩E) := by
    have M:=congrArg ENNReal.ofReal (marked_packet_test_law law ha hb t u hu k m)
    change ENNReal.ofReal (P.real ((L ⁻¹' S)∩A))=ENNReal.ofReal ((μ.prod ν).real ((Prod.fst ⁻¹' S)∩E)) at M
    rwa [ofReal_measureReal (measure_ne_top P _),ofReal_measureReal (measure_ne_top (μ.prod ν) _)] at M
  have scale:P A=(μ.prod ν) E:=by simpa only [Set.preimage_univ,Set.univ_inter] using prob Set.univ MeasurableSet.univ
  have W(x):ν (Prod.mk x ⁻¹' E)≤ENNReal.ofReal (weight x)*(μ.prod ν) E := by
    have H:=G hT ha hab hb width t k u ht hk hu x
    have V:=ENNReal.ofReal_le_ofReal H
    change ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' E))≤ENNReal.ofReal (weight x*P.real A) at V
    rwa [ofReal_measureReal (measure_ne_top ν _),ENNReal.ofReal_mul (wp x),ofReal_measureReal (measure_ne_top P _),scale] at V
  rw [prob S mS,scale]
  exact resampled_local_bound (packet_test_meas t a b k) W S mS
#print axioms raw_local_density_of_section
end KiwiLean.R007.Gaussian
