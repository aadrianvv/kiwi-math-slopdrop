import KiwiLean.R033.ReplicaJointSquares
import KiwiLean.R033.ObservedPairData
import KiwiLean.R033.FiniteBlockReplicas
/-! Squared conditional absolute continuity for the entire vector of original observed block marks. Borel tests may correlate all selected rows; in particular this applies to compact polynomial minimum events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem observed_joint_squares (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y U:Type}[MeasurableSpace Y][MeasurableSpace U](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(f:ℕ→Y→U),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    (∀i,Measurable (f i))→iIndepFun (fun (i:ℕ)(y:Y)=>(e i y,f i y)) W→
    ∀(H:ℕ),2≤H→∀(d:Fin (prefixCover H)→Prop)[DecidablePred d],∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀B:Set ({i//¬d i}→U),MeasurableSet B→
    let A:=observedPairEvent F H e S k h
    (W.real (A∩(fun (y:Y)(i:{j//¬d j})=>f i.val.val y) ⁻¹' B)/W.real A)^2≤
        W.real ((fun (y:Y)(i:{j//¬d j})=>f i.val.val y) ⁻¹' B)*C^(Fintype.card {i//¬d i}):=by
  obtain ⟨C,c0,Sq⟩:=replica_joint_squares F
  refine ⟨C,c0,?_⟩
  intro Y U mY mU W wp e f no mf ind H wh d dd S ne ran k h ck ch hk hh B mB
  let N:=prefixCover H
  let Z:Type:=(F.Ω×F.Ω)×U
  let X:=fun (i:ℕ)(y:Y)=>(e i y,f i y)
  have m(i:ℕ):Measurable (X i):=(no i).measurable.prodMk (mf i)
  let u:=fun (y:Y)(i:Fin (N+1))=>X i.val y
  let v:=fun (z:Fin (N+1)→Y)(i:Fin (N+1))=>X i.val (z i)
  let ρ:=Measure.pi fun i:Fin (N+1)=>W.map (X i.val)
  let V:=Measure.pi fun _:Fin (N+1)=>W
  have P:MeasurePreserving u W ρ ∧ MeasurePreserving v V ρ:=
    finite_block_replica_law W X m ind (fun i:Fin (N+1)=>i.val) Fin.val_injective
  let A:=replicaPairEvent F H (fun _ (z:Z)=>z.1) S k h
  have ma:MeasurableSet A:=replica_pair_meas F H _ (fun _=>measurable_fst) S ne ck ch
  let g:=fun (z:Fin (N+1)→Z)(i:{j//¬d j})=>(z i.val.castSucc).2
  have mg:Measurable g:=Measurable.of_eval (fun i=>measurable_snd.comp (measurable_pi_apply i.val.castSucc))
  let G:=A∩g ⁻¹' B
  have mG:MeasurableSet G:=ma.inter (mg mB)
  let G' := fun (t:{j//¬d j}→Y)(i:{j//¬d j})=>f i.val.val (t i)
  let E:=G' ⁻¹' B
  have me:MeasurableSet E:=(Measurable.of_eval (fun i:{j//¬d j}=>(mf i.val.val).comp (measurable_pi_apply i))) mB
  have EQ:∀J:Set (Fin (N+1)→Z),MeasurableSet J→W.real (u ⁻¹' J)=V.real (v ⁻¹' J):=
    fun J mJ=>congrArg ENNReal.toReal ((P.1.measure_preimage mJ.nullMeasurableSet).trans (P.2.measure_preimage mJ.nullMeasurableSet).symm)
  let w:=fun (y:Y)(i:{j//¬d j})=>f i.val.val y
  let c:=fun (z:Fin (N+1)→Y)(i:{j//¬d j})=>z i.val.castSucc
  have EU:observedPairEvent F H e S k h∩w ⁻¹' B=u ⁻¹' G:=rfl
  have EV:replicaPairEvent F H e S k h∩c ⁻¹' E=v ⁻¹' G:=rfl
  have jf:Function.Injective (fun i:{j//¬d j}=>i.val.val):=Fin.val_injective.comp Subtype.val_injective
  have fi:iIndepFun f W:=ind.comp (fun (_:ℕ)(v:(F.Ω×F.Ω)×U)=>v.2) (fun _=>measurable_snd)
  have rhs:W.real (w ⁻¹' B)=(Measure.pi (fun _:{j//¬d j}=>W)).real E:=
    finite_block_replica_probability W f mf fi _ jf mB
  dsimp only
  rw [EU,EQ _ mG,←EV,rhs]
  change (_/W.real (u ⁻¹' A))^2≤_
  rw [EQ _ ma]
  exact Sq W e no H wh d S ne ran k h ck ch hk hh E me
#print axioms observed_joint_squares
end KiwiLean.R033
