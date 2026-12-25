import KiwiLean.R033.PhysicalDriftPrefix
/-! The untouched odd-length middle has nonnegative deterministic
mean at either sign. Even old raw prefixes contribute only a uniformly
bounded alternating deterministic term in the near-edge region. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem untouched_drift_nonneg {n H:ℕ}(hn:Even n)(hh:Even H)(cut:2*H≤n){μ:ℝ}(mp:0<μ)(x:ℝ):
    0≤μ*(∑j∈Finset.Icc H (n-H),x^j):=by
  have E:Finset.Icc H (n-H)=Finset.Ico H (n-H+1):=by ext j;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
  rw [E,Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add]
  rw [←Finset.mul_sum]
  have odd:Odd (n-H+1-H):=by
    obtain ⟨a,ha⟩:=hn
    obtain ⟨b,hb⟩:=hh
    refine ⟨a-2*b,?_⟩
    omega
  exact mul_nonneg mp.le (mul_nonneg (hh.pow_nonneg _) odd.geom_sum_pos.le)

theorem old_alternating_prefix_bound {H:ℕ}(hp:0<H)(hh:Even H){x:ℝ}(x0:0≤x)
    (hi:x≤exp (1/(H:ℝ))):
    |∑j∈range H,(-x)^j|≤exp 1:=by
  have H0:0<(H:ℝ):=by exact_mod_cast hp
  have E:((-x)^H:ℝ)=x^H:=hh.neg_pow _
  have P:(∑j∈range H,(-x)^j)*(1+x)=1-x^H:=by
    have Q:=geom_sum_mul_neg (-x) H
    rw [E] at Q
    linear_combination Q
  have D:0<1+x:=by linarith
  have xh:x^H≤exp 1:=by
    calc x^H≤(exp (1/(H:ℝ)))^H:=pow_le_pow_left₀ x0 hi _
         _=exp 1:=by rw [←exp_nat_mul];congr 1;field_simp
  have ex:1≤exp 1:=one_le_exp_iff.mpr (by norm_num)
  have B:|1-x^H|≤exp 1:=abs_le.mpr ⟨by linarith only [xh,ex],by linarith only [pow_nonneg x0 H,ex]⟩
  have Q:=congrArg abs P
  rw [abs_mul,abs_of_pos D] at Q
  nlinarith only [Q,B,mul_nonneg (abs_nonneg (∑j∈range H,(-x)^j)) x0]

#print axioms untouched_drift_nonneg
#print axioms old_alternating_prefix_bound
end KiwiLean.R033
