import KiwiLean.R033.ReplicaMultipleLevels
import KiwiLean.R033.ObservedPairData
import KiwiLean.R033.FiniteBlockReplicas
/-! Full arbitrary-support level bound, transferred to the original law,
not just a separately drawn iid coefficient ensemble. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem observed_multiple_levels (F:FBM.{0} (1/2)){p q:ℝ}(conj:p.HolderConjugate q):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(f:ℕ→Y→ℝ),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    (∀i,Measurable (f i))→iIndepFun (fun (i:ℕ)(y:Y)=>(e i y,f i y)) W→
    ∀(H:ℕ),2≤H→∀(d:Fin (prefixCover H)→Prop)[DecidablePred d],∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀B:({i//¬d i})→Set ℝ,(∀i,MeasurableSet (B i))→
    let A:=observedPairEvent F H e S k h
    W.real (A∩{y|∀i:{j//¬d j},f i.val.val y∈B i})/W.real A≤
        ∏i,C*(W.real (f i.val.val ⁻¹' B i))^(1/p):=by
  obtain ⟨C,c0,Sq⟩:=replica_multiple_levels F conj
  refine ⟨C,c0,?_⟩
  intro Y mY W wp e f no mf ind H wh d dd S ne ran k h ck ch hk hh B mB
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
  let A:=replicaPairEvent F H (fun _ (z:Z)=>z.1) S k h
  have ma:MeasurableSet A:=replica_pair_meas F H _ (fun _=>measurable_fst) S ne ck ch
  let g:=fun (z:Fin (N+1)→Z)(i:{j//¬d j})=>(z i.val.castSucc).2
  have mg:Measurable g:=Measurable.of_eval (fun i=>measurable_snd.comp (measurable_pi_apply i.val.castSucc))
  let G:=A∩g ⁻¹' (Set.pi univ B)
  have mG:MeasurableSet G:=ma.inter (mg (MeasurableSet.univ_pi mB))
  let E:=fun i:{j//¬d j}=>f i.val.val ⁻¹' B i
  have EQ:∀J:Set (Fin (N+1)→Z),MeasurableSet J→W.real (u ⁻¹' J)=V.real (v ⁻¹' J):=
    fun J mJ=>congrArg ENNReal.toReal ((P.1.measure_preimage mJ.nullMeasurableSet).trans (P.2.measure_preimage mJ.nullMeasurableSet).symm)
  have EU:observedPairEvent F H e S k h∩{y|∀i:{j//¬d j},f i.val.val y∈B i}=u ⁻¹' G:=by
    ext y;constructor
    · rintro ⟨a,b⟩;exact ⟨a,fun i _=>b i⟩
    · rintro ⟨a,b⟩;exact ⟨a,fun i=>b i (Set.mem_univ _)⟩
  have EV:replicaPairEvent F H e S k h∩markedRowBox d E=v ⁻¹' G:=by
    ext y;constructor
    · rintro ⟨a,b⟩;exact ⟨a,fun i _=>b i⟩
    · rintro ⟨a,b⟩;exact ⟨a,fun i=>b i (Set.mem_univ _)⟩
  dsimp only
  rw [EU,EQ _ mG,←EV]
  change _/W.real (u ⁻¹' A)≤_
  rw [EQ _ ma]
  exact Sq W e no H wh d S ne ran k h ck ch hk hh E (fun i=>mf _ (mB i))
#print axioms observed_multiple_levels
end KiwiLean.R033
