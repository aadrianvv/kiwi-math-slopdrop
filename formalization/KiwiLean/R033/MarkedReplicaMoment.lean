import KiwiLean.R033.ReplicaExpectation
import KiwiLean.R033.PhysicalPosteriorL2
/-! Genuine physical two-sign posterior on a row of the complete replicated
array. Both genuine signed Gaussian events use the same coefficient samples.
The proof conditions on neither of the Brownian signs separately. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem marked_replica_moment (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    ∀(H:ℕ),2≤H→∀j:Fin (prefixCover H),∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀f:Y→ℝ,Measurable f→(∀x,0≤f x)→MemLp f 2 W→
    let V:=Measure.pi fun _:Fin (prefixCover H+1)=>W
    let A:=replicaPairEvent F H e S k h
    ((∫z in A,f (z j.castSucc) ∂V)/V.real A)^2≤(∫y,f y^2 ∂W)*C:=by
  obtain ⟨C,c0,K⟩:=physical_posterior_l2_price F
  refine ⟨C,c0,?_⟩
  intro Y mY W wp e noise H wide j S ne range k h ck ch hk hh f mf f0 f₂
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  have rp:0<R:=by dsimp only [R];positivity
  have q:(0:ℝ)<2:=by norm_num
  have qr:2*(2:ℝ)≤R:=by dsimp only [R];exact_mod_cast (show 2*2≤H+2 by omega)
  let p:=fun i:Fin N=>i≠j
  let j':{i//¬p i}:=⟨j,fun hj=>hj rfl⟩
  have only(i:{i//¬p i}):i=j':=Subtype.ext (not_ne_iff.mp i.property)
  let B:=zeroResidual F H
  let u:=fun i:{j//¬p j}=>e i.val.val
  have uc:u=(fun _:{j//¬p j}=>e j.val):=by
    funext i;exact congrArg (fun x:{j//¬p j}=>e x.val.val) (only i)
  have transport:=replica_selected_expectation F W e noise H p S ne k h ck ch
    (fun z:{i//¬p i}→Y=>f (z j')) (mf.comp (measurable_pi_apply j'))
  have price:=K q rp qr N B p j' only S ne range k h ck ch hk hh W (e j.val) (noise j.val) f f0 f₂
  dsimp only at price ⊢
  rw [←uc] at price
  exact (congrArg (fun x:ℝ=>x^2) transport).le.trans price
#print axioms marked_replica_moment
end KiwiLean.R033
