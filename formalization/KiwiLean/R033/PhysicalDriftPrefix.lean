import KiwiLean.R033.PositiveDrift
import Mathlib.Analysis.Complex.ExponentialBounds
/-! Near the right edge, a uniform relative bound on the actual centered
prefixes suffices for positivity on the whole continuum positive chart.
The linear prefix tolerance includes a fixed H-buffer and is paid only once. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real Finset

theorem geometric_mass_large {H n:ℕ}(hp:0<H)(hn:H≤n){x:ℝ}
    (lo:exp (-1/(H:ℝ))≤x)(_hi:x≤1):
    (H:ℝ)/3≤∑i∈range n,x^i:=by
  have x0:0≤x:=(exp_pos _).le.trans lo
  have H0:0<(H:ℝ):=by exact_mod_cast hp
  have point (i:ℕ)(im:i∈range H):(1:ℝ)/3≤x^i:=by
    have ih:i≤H:=(mem_range.mp im).le
    have ih':(i:ℝ)≤H:=by exact_mod_cast ih
    have E:-(1:ℝ)≤(i:ℝ)*(-1/(H:ℝ)):=by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ H0).mpr
      nlinarith only [ih']
    have e:exp (-1:ℝ)≤exp ((i:ℝ)*(-1/(H:ℝ))):=exp_le_exp.mpr E
    have u:(1:ℝ)/3≤exp (-1:ℝ):=by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (exp_pos _) Real.exp_one_lt_three.le
    exact u.trans (e.trans (by rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le lo _))
  have P:=sum_le_sum (s:=range H) (f:=fun _=>(1:ℝ)/3) (g:=fun i=>x^i) point
  have Q:=sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _=>pow_nonneg x0 i)
  simpa only [sum_const,card_range,nsmul_eq_mul,div_eq_mul_inv,one_mul] using P.trans Q

theorem physical_drift_prefix {H n:ℕ}(hp:0<H)(hn:H≤n)(u:ℕ→ℝ){μ x:ℝ}
    (mp:0<μ)(lo:exp (-1/(H:ℝ))≤x)(hi:x≤1)
    (bound:∀k,k≤n→|pref u k|≤μ/8*((H:ℝ)+k)):
    0<(kac n (fun j=>μ+u j)).eval x:=by
  have x0:0≤x:=(exp_pos _).le.trans lo
  have mass:=geometric_mass_large hp hn lo hi
  obtain ⟨N,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  let S:=∑i∈range (N+1),x^i
  have H0:0<(H:ℝ):=by exact_mod_cast hp
  have S0:0<S:=by change (H:ℝ)/3≤S at mass; linarith only [mass,H0]
  have Hle:(H:ℝ)≤3*S:=by change (H:ℝ)/3≤S at mass;linarith
  have E: x^N+(1-x)*∑i∈range N,x^i=1:=by
    rw [mul_comm (1-x),geom_sum_mul_neg];ring
  have L:x^N*((N:ℝ)+1)+(1-x)*∑i∈range N,x^i*((i:ℝ)+1)=S:=by
    have A:=positive_abel N (fun _=>(1:ℝ)) x
    simpa [kac_eval,pref,Finset.sum_const,nsmul_eq_mul,S,Nat.cast_succ,one_mul] using A.symm
  have absBound : abs (x^N*pref u (N+1)+(1-x)*∑i∈range N,x^i*pref u (i+1)) ≤
      x^N*abs (pref u (N+1))+(1-x)*∑i∈range N,x^i*abs (pref u (i+1)) := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (pow_nonneg x0 _),abs_mul,abs_of_nonneg (sub_nonneg.mpr hi)]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hi)
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum;intro i _;rw [abs_mul,abs_of_nonneg (pow_nonneg x0 _)]
  have centerBound : x^N*abs (pref u (N+1))+(1-x)*∑i∈range N,x^i*abs (pref u (i+1)) ≤
      x^N*(μ/8*((H:ℝ)+(N+1:ℕ)))+(1-x)*∑i∈range N,x^i*(μ/8*((H:ℝ)+(i+1:ℕ))) := by
    exact add_le_add (mul_le_mul_of_nonneg_left (bound _ le_rfl) (pow_nonneg x0 _))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi' =>mul_le_mul_of_nonneg_left
        (bound _ (by have :=mem_range.mp hi';omega)) (pow_nonneg x0 _)) (sub_nonneg.mpr hi))
  have centered:abs ((kac (N+1) u).eval x)≤(μ/8)*((H:ℝ)+S):=by
    rw [positive_abel]
    apply (absBound.trans centerBound).trans_eq
    push_cast
    have eqSum : (∑i∈range N,x^i*(μ/8*((H:ℝ)+((i:ℝ)+1)))) =
        μ/8*((H:ℝ)*(∑i∈range N,x^i)+∑i∈range N,x^i*((i:ℝ)+1)) := by
      calc _ = ∑i∈range N,(μ/8*((H:ℝ)*x^i)+μ/8*(x^i*((i:ℝ)+1))) := by
             apply Finset.sum_congr rfl;intro i _;ring
           _ = _ := by
             rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
             ring
    rw [eqSum]
    linear_combination (μ/8*(H:ℝ))*E+(μ/8)*L
  have add:(kac (N+1) (fun j=>μ+u j)).eval x = μ*S+(kac (N+1) u).eval x:=by
    simp only [kac_eval,add_mul,Finset.sum_add_distrib,←Finset.mul_sum,S]
  rw [add]
  have B:|(kac (N+1) u).eval x|≤μ*S/2:=centered.trans (by nlinarith only [mul_le_mul_of_nonneg_left Hle (show 0≤μ/8 by positivity)])
  linarith only [neg_le_abs ((kac (N+1) u).eval x), B, mul_pos mp S0]

#print axioms physical_drift_prefix
end KiwiLean.R033
