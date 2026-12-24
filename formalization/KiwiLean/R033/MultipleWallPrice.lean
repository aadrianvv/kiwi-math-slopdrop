import KiwiLean.R033.ConditionalBlockSection
/-! Product cost for any finite collection of soft barriers on the *same*
continuous Kac window. There is no separation assumption on the centres,
and no independence assumption on the surviving Gaussian process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
def pricedWall {ι:Type*} (η:ℝ) (T:Finset ι) (D c:ι→ℝ) (x:ℝ):ℝ:=
  ∑i∈T,D i*exp (-η*|x-c i|)
theorem pricedWall_cont {ι:Type*} (η:ℝ) (T:Finset ι) (D c:ι→ℝ):Continuous (pricedWall η T D c):=by
  unfold pricedWall;exact continuous_finsetSum _ (fun i _=>continuous_const.mul
    (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs)))
theorem pricedWall_nonneg {ι:Type*} (η:ℝ) (T:Finset ι) (D c:ι→ℝ) (dn:∀i,0≤D i) (x:ℝ):
    0≤pricedWall η T D c x:=Finset.sum_nonneg (fun i _=>mul_nonneg (dn i) (exp_pos _).le)

theorem multiple_kac_wall_price {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    (∀x∈S,a≤exp x ∧ exp x≤b)→∀{ι:Type} (T:Finset ι) (D c:ι→ℝ), (∀i,0≤D i) →
    ∀(k:ℝ→ℝ),Continuous k→(∀x∈S,0≤k x)→
    Q.μ.real (below Q.X S (fun x=>k x+pricedWall η T D c x))≤
      (∏i∈T,(A*(1+D i)^K))*Q.μ.real (below Q.X S k):=by
  classical
  obtain ⟨K,A,k0,a0,M⟩:=continuous_kac_wall_price hη
  refine ⟨K,A,k0,a0,?_⟩
  intro a b ha hab Q S ne band ι T D c dn
  induction T using Finset.induction_on with
  | empty=>intro k _ _;simp [pricedWall]
  | @insert j T nj ih=>
    intro k ck hk
    let l:=fun x=>k x+pricedWall η T D c x
    have cl:Continuous l:=ck.add (pricedWall_cont η T D c)
    have lp:∀x∈S,0≤l x:=fun x hx=>add_nonneg (hk x hx) (pricedWall_nonneg η T D c dn x)
    have E:(fun x=>k x+pricedWall η (insert j T) D c x)=(fun x=>l x+D j*exp (-η*|x-c j|)):=by
      funext x;simp only [pricedWall,l,sum_insert nj];ring
    rw [E,prod_insert nj]
    have w0:0≤A*(1+D j)^K:=mul_nonneg a0.le (rpow_nonneg (by linarith only [dn j]) _)
    exact (M ha hab Q S ne l cl (c j) (dn j) band lp).trans
      ((mul_le_mul_of_nonneg_left (ih k ck hk) w0).trans_eq (mul_assoc ..).symm)
#print axioms multiple_kac_wall_price
end KiwiLean.R033
