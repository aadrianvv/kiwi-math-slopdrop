import KiwiLean.R033.WindowBarrierPrice
import KiwiLean.R033.SectionInput
/-! An actual continuum near-wall probability, relative to the original
rare Gaussian survival event. The length of the outside test interval,
the total number of constraints and the barrier itself cost nothing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal

theorem below_in_dense_tests {a b:ℝ}(Q:PathLaw (windowKernel a b))(S:Set ℝ)(z:ℕ→S)(hz:DenseRange z)
    (k:ℝ→ℝ)(ck:Continuous k):below Q.X S k={w|∀i,Q.X (z i) w≤k (z i)}:=by
  ext w
  constructor
  · exact fun g i=>g _ (z i).2
  · intro h x hx
    exact hz.induction_on (p:=fun v=>Q.X v w≤k v) ⟨x,hx⟩
      (isClosed_le ((Q.cont w).comp continuous_subtype_val) (ck.comp continuous_subtype_val)) h

theorem physical_window_margin : ∃K:ℝ,0≤K ∧ ∀{a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S U:Set ℝ),S.Nonempty→U⊆S→∀s:ℝ,U⊆Icc s (s+1)→(∀t∈U,a≤exp t ∧ exp t≤b)→
    ∀k:ℝ→ℝ,Continuous k→(∀t∈U,0≤k t)→∀e:ℝ,0≤e→e≤1→
    Q.μ.real (below Q.X S k \ below Q.X U (fun x=>k x-e))≤K*e*Q.μ.real (below Q.X S k):=by
  obtain ⟨K,k0,M⟩:=kac_window_block_cost
  refine ⟨K,k0,?_⟩
  intro a b ap ab Q S U ne inside s unit band k ck pos e e0 e1
  by_cases nu:U.Nonempty
  · let := ne.to_subtype
    let iu:Nonempty U:=nu.to_subtype
    let _ :=iu
    obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq S
    obtain ⟨v,hv⟩:=TopologicalSpace.exists_dense_seq U
    let A:=below Q.X S k
    let B:=below Q.X U (fun x=>k x-e)
    have E₀:A∩below Q.X U k=A:=inter_eq_left.mpr (fun w h t ht=>h t (inside ht))
    have MB:MeasurableSet B:=light_window_below_meas Q U nu (ck.sub continuous_const)
    have VA:=M ap ab Q s (fun i=>(z i:ℝ)) (fun i=>(v i:ℝ)) (fun i=>k (z i)) (fun i=>k (v i))
      (fun i=>unit (v i).2) (fun i=>band _ (v i).2) (fun i=>pos _ (v i).2)
    have P:=VA.2 e e0 e1
    change Q.μ.real ({w|∀i,Q.X (z i) w≤k (z i)}∩{w|∀i,Q.X (v i) w≤k (v i)+0})-
       Q.μ.real ({w|∀i,Q.X (z i) w≤k (z i)}∩{w|∀i,Q.X (v i) w≤k (v i)+ -e}) ≤
       K*e*Q.μ.real ({w|∀i,Q.X (z i) w≤k (z i)}∩{w|∀i,Q.X (v i) w≤k (v i)+0}) at P
    simp only [add_zero,←sub_eq_add_neg,←below_in_dense_tests Q S z hz k ck,
      ←below_in_dense_tests Q U v hv k ck,←below_in_dense_tests Q U v hv (fun x=>k x-e) (ck.sub continuous_const)] at P
    change Q.μ.real (A∩below Q.X U k)-Q.μ.real (A∩B)≤K*e*Q.μ.real (A∩below Q.X U k) at P
    rw [E₀] at P
    have H:=measureReal_sdiff_add_inter (μ:=Q.μ) (s:=A) MB
    change Q.μ.real (A\B)≤K*e*Q.μ.real A
    linarith only [P,H]
  · have U0:U=∅:=not_nonempty_iff_eq_empty.mp nu
    subst U
    have empty:below Q.X (∅:Set ℝ) (fun x=>k x-e)=univ:=by ext w;simp [below]
    rw [empty,sdiff_univ,measureReal_empty]
    positivity
#print axioms physical_window_margin
end KiwiLean.R033