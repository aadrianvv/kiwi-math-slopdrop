import KiwiLean.R033.PhysicalJointSquares
import KiwiLean.R033.ReplicaSelectedRatio
/-! The density bound for arbitrary joint selected coefficient events on the actual finite replica vector. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem replica_joint_squares (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    ∀(H:ℕ),2≤H→∀(d:Fin (prefixCover H)→Prop)[DecidablePred d],∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀E:Set ({i//¬d i}→Y),MeasurableSet E→
    let V:=Measure.pi fun _:Fin (prefixCover H+1)=>W
    let A:=replicaPairEvent F H e S k h
    (V.real (A∩(fun z i=>z i.val.castSucc) ⁻¹' E)/V.real A)^2≤
      (Measure.pi (fun _:{j//¬d j}=>W)).real E*C^(Fintype.card {i//¬d i}):=by
  obtain ⟨C,c0,K⟩:=physical_joint_squares F
  refine ⟨C,c0,?_⟩
  intro Y mY W wp e noise H wide d dec S ne ran k h ck ch hk hh E me
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  let pos:(0:ℝ)<2:=by norm_num
  have rp:0<R:=by dsimp only [R];positivity
  have qr:2*(2:ℝ)≤R:=by dsimp only [R];exact_mod_cast (show 2*2≤H+2 by omega)
  let B:=zeroResidual F H
  let u:=fun (i:{j//¬d j})=>e i.val.val
  let ν:=fun _:{j//¬d j}=>W
  dsimp only
  rw [replica_selected_ratio F W e noise H d S ne k h ck ch E me]
  exact K pos rp qr N B d S ne ran k h ck ch hk hh ν u (fun i=>noise i.val.val) E me
#print axioms replica_joint_squares
end KiwiLean.R033
