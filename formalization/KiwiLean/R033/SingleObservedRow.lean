import KiwiLean.R033.ObservedJointSquares
/-! An actual Borel row under the two simultaneous Gaussian signs, including
an index chosen as a function of the finite horizon. Mark and noise on the
same row may be arbitrarily dependent. The probability of a null event
stays zero and there is no denominator-positivity assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem single_observed_row (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y X:Type}[MeasurableSpace Y][MeasurableSpace X](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(f:ℕ→Y→X),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    (∀i,Measurable (f i))→iIndepFun (fun (i:ℕ)(y:Y)=>(e i y,f i y)) W→
    ∀(H:ℕ),2≤H→∀j:Fin (prefixCover H),∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀B:Set X,MeasurableSet B→
    let A:=observedPairEvent F H e S k h
    (W.real (A∩f j.val ⁻¹' B)/W.real A)^2≤C*W.real (f j.val ⁻¹' B):=by
  obtain ⟨C,c0,Sq⟩:=observed_joint_squares F
  refine ⟨C,c0,?_⟩
  intro Y X mY mX W wp e f no mf ind H wh j S ne band k h ck ch kp hp B mb
  classical
  let d:=fun i:Fin (prefixCover H)=>i≠j
  let I:Type:={i//¬d i}
  let a:I:=⟨j,not_not_intro rfl⟩
  let _ :Unique I:={default:=a,uniq:=fun i=>Subtype.ext (not_ne_iff.mp i.property)}
  let T:=fun g:I→X=>g a
  have P:=Sq W e f no mf ind H wh d S ne band k h ck ch kp hp (T ⁻¹' B) ((measurable_pi_apply a) mb)
  dsimp only at P ⊢
  change (_/_)^2≤W.real (f j.val ⁻¹' B)*C^(Fintype.card I) at P
  rw [Fintype.card_unique,pow_one,mul_comm (W.real _)] at P
  exact P
#print axioms single_observed_row
end KiwiLean.R033
