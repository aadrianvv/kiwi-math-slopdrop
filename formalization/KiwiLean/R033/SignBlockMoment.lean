import KiwiLean.R033.SignBlockPriceDefs
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology
theorem brownPrice_law (F:FBM (1/2)){n:ℕ}(hn:0<n):
    Integrable (brownPrice F n) F.μ ∧ (∫w,brownPrice F n w ∂F.μ)≤ sqrt ((n:ℝ)*(∫w,‖F.block 1 w‖^4 ∂F.μ)):=by
  obtain ⟨I,B⟩:=brownian_cell_envelope F hn
  let L : HasLaw (F.block n) (F.μ.map (F.block n)) F.μ:=⟨(F.block_measurable _).aemeasurable,rfl⟩
  exact ⟨L.integrable_comp I,(L.integral_comp (cellEnvelopeSq_meas n).aestronglyMeasurable).trans_le B⟩

theorem sign_price_integral (F:FBM (1/2)){n:ℕ}(hn:0<n)(P:Measure (PairPaths n))[IsProbabilityMeasure P]
    (Q:Measure (SignBlock F n))[IsProbabilityMeasure Q]
    (vs:MeasurePreserving Prod.snd Q (P.prod P))(ws:MeasurePreserving Prod.fst Q (F.μ.prod F.μ))
    (I:Integrable (@pathLoss n) P):
    Integrable (signBlockPrice F n) Q ∧
    (∫z,signBlockPrice F n z ∂Q)≤8*(∫v,pathLoss v ∂P)+128*sqrt ((2*(n:ℝ))*(∫w,‖F.block 1 w‖^4 ∂F.μ)):=by
  let A:=fun z:SignBlock F n=>pathLoss z.2.1
  let B:=fun z:SignBlock F n=>pathLoss z.2.2
  let C:=fun z:SignBlock F n=>brownPrice F (2*n) z.1.1
  let D:=fun z:SignBlock F n=>brownPrice F (2*n) z.1.2
  have P₁:MeasurePreserving (fun z:SignBlock F n=>z.2.1) Q P:=measurePreserving_fst.comp vs
  have P₂:MeasurePreserving (fun z:SignBlock F n=>z.2.2) Q P:=measurePreserving_snd.comp vs
  have W₁:MeasurePreserving (fun z:SignBlock F n=>z.1.1) Q F.μ:=measurePreserving_fst.comp ws
  have W₂:MeasurePreserving (fun z:SignBlock F n=>z.1.2) Q F.μ:=measurePreserving_snd.comp ws
  obtain ⟨J,L⟩:=brownPrice_law F (n:=2*n) (by omega)
  have IA:Integrable A Q:=P₁.hasLaw.integrable_comp I
  have IB:Integrable B Q:=P₂.hasLaw.integrable_comp I
  have IC:Integrable C Q:=W₁.hasLaw.integrable_comp J
  have ID:Integrable D Q:=W₂.hasLaw.integrable_comp J
  refine ⟨((IA.add IB).add ((IC.add ID).const_mul 16)).const_mul 4,?_⟩
  have AE: (∫z,A z ∂Q)=∫x,pathLoss x ∂P:=P₁.hasLaw.integral_comp (pathLoss_meas n).aestronglyMeasurable
  have BE: (∫z,B z ∂Q)=∫x,pathLoss x ∂P:=P₂.hasLaw.integral_comp (pathLoss_meas n).aestronglyMeasurable
  have CE: (∫z,C z ∂Q)=∫x,brownPrice F (2*n) x ∂F.μ:=W₁.hasLaw.integral_comp (brownPrice_meas F _).aestronglyMeasurable
  have DE: (∫z,D z ∂Q)=∫x,brownPrice F (2*n) x ∂F.μ:=W₂.hasLaw.integral_comp (brownPrice_meas F _).aestronglyMeasurable
  change (∫z,4*(A z+B z+16*(C z+D z)) ∂Q)≤_
  have AB:Integrable (fun z=>A z+B z) Q:=IA.add IB
  have CD:Integrable (fun z=>16*(C z+D z)) Q:=(IC.add ID).const_mul 16
  rw [integral_const_mul,integral_add AB CD,
      integral_add IA IB,integral_const_mul,integral_add IC ID,AE,BE,CE,DE]
  push_cast at L
  linarith only [L]

#print axioms sign_price_integral
end KiwiLean.R033
