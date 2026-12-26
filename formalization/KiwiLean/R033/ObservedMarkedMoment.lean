import KiwiLean.R033.ObservedPairData
import KiwiLean.R033.MarkedReplicaMoment
import KiwiLean.R033.FiniteBlockReplicas
/-! Uniform true conditional expectation of an actual mark on *the original
common probability space*. Raw marks may be correlated with both signs on
their own row, and selected rows need not have identical laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem observed_marked_moment (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(f:ℕ→Y→ℝ), (∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    (∀i,Measurable (f i))→iIndepFun (fun (i:ℕ)(y:Y)=>(e i y,f i y)) W→
    ∀(H:ℕ),2≤H→∀j:Fin (prefixCover H),∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    (∀x,0≤f j.val x)→MemLp (f j.val) 2 W→
    let A:=observedPairEvent F H e S k h
    ((∫y in A,f j.val y ∂W)/W.real A)^2≤(∫y,f j.val y^2 ∂W)*C:=by
  obtain ⟨C,c0,Sq⟩:=marked_replica_moment F
  refine ⟨C,c0,?_⟩
  intro Y mY W wp e f no mf ind H wh j S ne range k h ck ch hk hh f0 f₂
  let N:=prefixCover H
  let Z:Type:=(F.Ω×F.Ω)×ℝ
  let X:=fun (i:ℕ)(y:Y)=>(e i y,f i y)
  have m(i:ℕ):Measurable (X i):=(no i).measurable.prodMk (mf i)
  let u:=fun (y:Y)(i:Fin (N+1))=>X i.val y
  let v:=fun (z:Fin (N+1)→Y)(i:Fin (N+1))=>X i.val (z i)
  let ρ:=Measure.pi fun i:Fin (N+1)=>W.map (X i.val)
  let V:=Measure.pi fun _:Fin (N+1)=>W
  have P:MeasurePreserving u W ρ ∧ MeasurePreserving v V ρ:=
    finite_block_replica_law W X m ind (fun i:Fin (N+1)=>i.val) Fin.val_injective
  let g:=fun z:Fin (N+1)→Z=>(z j.castSucc).2
  have mg:Measurable g:=measurable_snd.comp (measurable_pi_apply _)
  let A:=replicaPairEvent F H (fun _ (z:Z)=>z.1) S k h
  have ma:MeasurableSet A:=replica_pair_meas F H _ (fun _=>measurable_fst) S ne ck ch
  have J:(∫y in u ⁻¹' A,g (u y) ∂W)=∫z in v ⁻¹' A,g (v z) ∂V:=
    (physical_set_transport P.1 ma mg).trans (physical_set_transport P.2 ma mg).symm
  have M:W.real (u ⁻¹' A)=V.real (v ⁻¹' A):=congrArg ENNReal.toReal
    ((P.1.measure_preimage ma.nullMeasurableSet).trans (P.2.measure_preimage ma.nullMeasurableSet).symm)
  change ((∫y in u ⁻¹' A,g (u y) ∂W)/W.real (u ⁻¹' A))^2≤_
  rw [J,M]
  exact Sq W e no H wh j S ne range k h ck ch hk hh _ (mf _) f0 f₂
#print axioms observed_marked_moment
end KiwiLean.R033
