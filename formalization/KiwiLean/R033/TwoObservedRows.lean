import KiwiLean.R033.ObservedJointSquares
/-! An arbitrary Borel observation depending simultaneously on two genuine
physical rows has a uniform squared conditional price. The observation
may splice the two paths and the two indices can change with the degree.
No factorization after conditioning is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem two_observed_rows (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y X:Type}[MeasurableSpace Y][MeasurableSpace X](W:Measure Y)[IsProbabilityMeasure W]
    (e:ℕ→Y→F.Ω×F.Ω)(f:ℕ→Y→X),(∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))→
    (∀i,Measurable (f i))→iIndepFun (fun (i:ℕ)(y:Y)=>(e i y,f i y)) W→
    ∀(H:ℕ),2≤H→∀a b:Fin (prefixCover H),∀(S:Set ℝ),S.Nonempty→
    (∀x∈S,2≤exp x ∧ exp x≤(H:ℝ)+2)→
    ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
    ∀B:Set (X×X),MeasurableSet B→
    let A:=observedPairEvent F H e S k h
    let U:=fun y=>(f a.val y,f b.val y)
    (W.real (A∩U ⁻¹' B)/W.real A)^2≤C*W.real (U ⁻¹' B):=by
  obtain ⟨C,c0,Sq⟩:=observed_joint_squares F
  let M:=max C 1
  have one:1≤M:=le_max_right .. 
  refine ⟨M^2,pow_pos (by linarith only [one]) _,?_⟩
  intro Y X mY mX W wp e f no mf ind H wh a b S ne band k h ck ch kp hp B mb
  classical
  let d:=fun i:Fin (prefixCover H)=>i≠a ∧ i≠b
  let J:Type:={i//¬d i}
  let l:J:=⟨a,fun e=>e.1 rfl⟩
  let r:J:=⟨b,fun e=>e.2 rfl⟩
  let U:=fun v:J→X=>(v l,v r)
  have w:Measurable U:=(measurable_pi_apply l).prodMk (measurable_pi_apply r)
  have L(j:J):j.val=a ∨ j.val=b:=by by_cases z:j.val=a;exact Or.inl z;exact Or.inr (not_ne_iff.mp (fun h=>j.property ⟨z,h⟩))
  let t:=fun j:J=>decide (j.val=a)
  have it:Function.Injective t:=by
    intro i j eq
    by_cases h:i.val=a <;>by_cases h':j.val=a
    · exact Subtype.ext (h.trans h'.symm)
    · simp [t,h,h'] at eq
    · simp [t,h,h'] at eq
    · exact Subtype.ext (((L i).resolve_left h).trans ((L j).resolve_left h').symm)
  have card:Fintype.card J≤2:=by simpa only [Fintype.card_bool] using Fintype.card_le_of_injective t it
  have rate:C^(Fintype.card J)≤M^2:=(pow_le_pow_left₀ c0.le (le_max_left ..) _).trans (pow_le_pow_right₀ one card)
  have P:=Sq W e f no mf ind H wh d S ne band k h ck ch kp hp (U ⁻¹' B) (w mb)
  dsimp only at P ⊢
  let Z:=fun y=>(f a.val y,f b.val y)
  change (_/_)^2≤W.real (Z ⁻¹' B)*C^(Fintype.card J) at P
  exact P.trans (by rw [mul_comm (M^2)];exact mul_le_mul_of_nonneg_left rate measureReal_nonneg)
#print axioms two_observed_rows
end KiwiLean.R033
