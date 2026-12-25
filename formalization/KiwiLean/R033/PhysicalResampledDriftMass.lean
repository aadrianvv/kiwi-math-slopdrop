import KiwiLean.R033.WordStrings
import KiwiLean.R033.PhysicalDriftPrefix
/-! A fresh robust positive word at the two ends of the Kac polynomial
provides a uniform fraction of the full geometric mass when the untouched
interior has positive mean. No separate regimes in the distance from 1. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset Real

theorem even_geometric_mass (L:ℕ)(x:ℝ):
    (∑j∈range (2*L),x^j)=(1+x)*evenMass L x:=by
  induction L with
  | zero=>simp [evenMass]
  | succ L ih=>
    rw [show 2*(L+1)=2*L+2 by omega,Finset.sum_range_add,ih,evenMass_add]
    simp only [evenMass,pow_zero,Finset.sum_range_succ]
    rw [←pow_mul]
    ring

theorem opposite_geometric_le (n H:ℕ)(cut:2*H≤n){x:ℝ}(x0:0≤x)(x1:x≤1):
    (∑j∈range H,x^(n-j))≤∑j∈range H,x^j:=by
  apply sum_le_sum
  intro j hj
  exact pow_le_pow_of_le_one x0 x1 (by have :=mem_range.mp hj;omega)

theorem fresh_mass_scalar {O M T F G κ μ:ℝ}
    (o:0≤O)(m:0≤M)(_t:0≤T)(ht:T≤O)(g:0≤G)
    (kp:0<κ)(mp:0<μ)(f:κ/2*O≤F):
    min (κ/4) μ*(O+M+T)≤F+μ*M+G:=by
  let c:=min (κ/4) μ
  have cp:0<c:=lt_min (by positivity) mp
  have c1:c≤κ/4:=min_le_left _ _
  have c2:c≤μ:=min_le_right _ _
  change c*(O+M+T)≤F+μ*M+G
  nlinarith only [mul_le_mul_of_nonneg_left ht cp.le,
    mul_le_mul_of_nonneg_right c1 o,mul_le_mul_of_nonneg_right c2 m,f,g]

theorem fresh_positive_drift_mass (n L:ℕ)(cut:4*L≤n)
    (a b:ℕ→ℝ){μ κ x:ℝ}(mp:0<μ)(kp:0<κ)(x0:0<x)(x1:x≤1)
    (left:κ*evenMass L x≤(kac (2*L) a).eval x)
    (right:0≤∑j∈range (2*L),b j*x^(n-j)):
    min (κ/4) μ*((∑j∈range (2*L),x^j)+
      (∑j∈Icc (2*L) (n-2*L),x^j)+(∑j∈range (2*L),x^(n-j)))≤
      (kac (2*L) a).eval x+μ*(∑j∈Icc (2*L) (n-2*L),x^j)+
      ∑j∈range (2*L),b j*x^(n-j):=by
  have O: (∑j∈range (2*L),x^j)≤2*evenMass L x:=by
    rw [even_geometric_mass]
    exact mul_le_mul_of_nonneg_right (by linarith) (evenMass_nonneg _ _)
  have f:κ/2*(∑j∈range (2*L),x^j)≤(kac (2*L) a).eval x:=by
    nlinarith only [mul_le_mul_of_nonneg_left O (show 0≤κ/2 by positivity),left]
  exact fresh_mass_scalar (sum_nonneg fun _ _=>pow_nonneg x0.le _)
    (sum_nonneg fun _ _=>pow_nonneg x0.le _) (sum_nonneg fun _ _=>pow_nonneg x0.le _)
    (opposite_geometric_le n _ (by omega) x0.le x1) right kp mp f

#print axioms fresh_positive_drift_mass
end KiwiLean.R033
