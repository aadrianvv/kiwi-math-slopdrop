import KiwiLean.R007.NoiseVariance
import KiwiLean.R007.ShellGeometry
/-! An actual endpoint covariance translates the whole finite
barrier only by a uniformly summable terminal profile. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set
open scoped RealInnerProductSpace

theorem terminal_covariance_wall {T t η:ℝ}(e:0≤η)(eh:η≤1/4)(ht:t∈Icc 0 T):
    ⟪interior T t,interior T T⟫≤2*exp (-η*endDepth T t):=by
  let d:=T-t
  have d0:0≤d:=sub_nonneg.mpr ht.2
  have hp:1+d/2≤2*exp (d/4):=by linarith only [add_one_le_exp (d/4)]
  have geom:covariance (T-t)≤2*exp (-η*endDepth T t):=by
    rw [covariance,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    change (1+d/2)*exp (-d/2)≤_
    calc _≤(2*exp (d/4))*exp (-d/2):=mul_le_mul_of_nonneg_right hp (exp_pos _).le
         _=2*exp (-d/4):=by rw [mul_assoc,←exp_add];congr 2;ring
         _≤_:=by
           apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
           have b:=mul_le_mul_of_nonneg_left (min_le_right t (T-t)) e
           have h:=mul_le_mul_of_nonneg_right eh d0
           change η*endDepth T t≤η*d at b
           linarith only [b,h]
  rw [interior_gram T t T ht ⟨ht.1.trans ht.2,le_rfl⟩]
  linarith only [geom,exp_pos (-(t+T)/2),exp_pos (-(2*T-t-T)/2)]

theorem terminal_variance_bound {T:ℝ}(tp:0<T):0<‖interior T T‖ ∧ ‖interior T T‖^2≤1:=by
  have h:=interior_gram T T T ⟨tp.le,le_rfl⟩ ⟨tp.le,le_rfl⟩
  rw [real_inner_self_eq_norm_sq,sub_self] at h
  have n:(-(2*T-T-T)/2:ℝ)=0:=by ring
  have m:(-(T+T)/2:ℝ)= -T:=by ring
  rw [n,m] at h
  simp only [covariance,abs_zero,zero_div,neg_zero,exp_zero,mul_one,add_zero] at h
  have e:exp (-T)<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr tp)
  constructor
  · have ne:‖interior T T‖≠0:=by intro he;rw [he] at h;nlinarith only [h,e]
    exact lt_of_le_of_ne (norm_nonneg _) ne.symm
  · linarith only [h,exp_pos (-T)]
#print axioms terminal_covariance_wall
#print axioms terminal_variance_bound
end KiwiLean.R007.Gaussian
