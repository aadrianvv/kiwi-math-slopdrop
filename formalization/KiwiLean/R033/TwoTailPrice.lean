import KiwiLean.R033.ContinuousWallPrice
/-! Restoring a (possibly clipped) logarithmic core and paying for two
bounded, exponentially decaying residual tails uses a constant independent
of both the amplitude and the total duration. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal
def residualTail (r t:ℝ):ℝ:=exp (-(1/2:ℝ)*|t-r|)
theorem two_tail_price : ∃M:ℝ,0<M ∧ ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
    (S:Set ℝ),S.Nonempty→∀(k:ℝ→ℝ),Continuous k→(∀x∈S,a≤exp x∧exp x≤b)→(∀x∈S,0≤k x)→
    ∀l r:ℝ,Q.μ.real (below Q.X S (fun t=> k t+residualTail l t+residualTail r t))≤ M*Q.μ.real (below Q.X S k):=by
  obtain ⟨K,A,_,hA,M⟩:=continuous_kac_wall_price (show (0:ℝ)<1/2 by norm_num)
  let m:=A*(2:ℝ)^K
  have pm:0<m:=mul_pos hA (rpow_pos_of_pos (by norm_num) _)
  refine ⟨m^2,sq_pos_of_pos pm,?_⟩
  intro a b ha hab Q S ne k ck band hk l r
  let k₁:=fun t=>k t+residualTail l t
  have C:Continuous k₁:=ck.add (continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const).abs))
  have h1:∀x∈S,0≤k₁ x:=fun x hx=>add_nonneg (hk x hx) (exp_pos _).le
  have p1:Q.μ.real (below Q.X S k₁)≤m*Q.μ.real (below Q.X S k):=by
    simpa only [k₁,residualTail,m,one_mul,one_add_one_eq_two] using (M ha hab Q S ne k ck l (D:=1) zero_le_one band hk)
  have p2:Q.μ.real (below Q.X S (fun t=>k t+residualTail l t+residualTail r t))≤m*Q.μ.real (below Q.X S k₁):=by
    simpa only [k₁,residualTail,m,one_mul,one_add_one_eq_two] using (M ha hab Q S ne k₁ C r (D:=1) zero_le_one band h1)
  exact (p2.trans (mul_le_mul_of_nonneg_left p1 pm.le)).trans_eq (by ring)


#print axioms two_tail_price
end KiwiLean.R033
