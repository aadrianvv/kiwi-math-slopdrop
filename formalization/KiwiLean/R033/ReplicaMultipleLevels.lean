import KiwiLean.R033.PhysicalMultipleLevels
import KiwiLean.R033.ReplicaSelectedRatio
/-! An arbitrary configuration of large marks in the true finite replica
model, under both physical Gaussian sign tests. The marking events can
separately depend on every component of their own raw row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def markedRowBox {Y:Type}{n:ℕ}(d:Fin n→Prop)(E:({i//¬d i})→Set Y):Set (Fin (n+1)→Y):=
 {z | ∀i:{j//¬d j},z i.val.castSucc∈E i}

theorem replica_multiple_levels (F:FBM.{0} (1/2)){p q:ℝ}(conj:p.HolderConjugate q):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    ∀(H:ℕ),2≤H→∀(d:Fin (prefixCover H)→Prop)[DecidablePred d],∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀E:({i//¬d i})→Set Y,(∀i,MeasurableSet (E i))→
    let V:=Measure.pi fun _:Fin (prefixCover H+1)=>W
    let A:=replicaPairEvent F H e S k h
    V.real (A∩markedRowBox d E)/V.real A≤∏i,C*(W.real (E i))^(1/p):=by
  obtain ⟨C,c0,K⟩:=physical_multiple_levels F conj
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
  have E':markedRowBox d E=(fun (z:Fin (N+1)→Y)(i:{j//¬d j})=>z i.val.castSucc) ⁻¹' (univ.pi E):=by
    ext z;constructor
    · intro a i _;exact a i
    · intro a i;exact a i (Set.mem_univ _)
  dsimp only
  rw [E',replica_selected_ratio F W e noise H d S ne k h ck ch (univ.pi E) (MeasurableSet.univ_pi me)]
  exact K pos rp qr N B d S ne ran k h ck ch hk hh ν u (fun i=>noise i.val.val) E me
#print axioms replica_multiple_levels
end KiwiLean.R033
