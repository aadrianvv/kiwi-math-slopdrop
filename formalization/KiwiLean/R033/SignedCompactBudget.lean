import KiwiLean.R033.IIDCovariance
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
/-! The two-sided compact Kac test has a common absolute tail proxy. Its
true conditional expected value is geometric, uniformly in the degree;
no independence or density under the conditional law is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

def compactRemainder (u:ℕ→ℝ)(m d:ℕ)(r:ℝ):ℝ:=
  ∑j∈range (d-m),|u (m+j)| *r^(m+j)

theorem compact_remainder_osc (u:ℕ→ℝ){m d:ℕ}(md:m≤d){x r:ℝ}(hx:|x|≤r):
    |(kac d u).eval x-(kac m u).eval x|≤compactRemainder u m d r:=by
  rw [kac_eval,kac_eval,show (∑j∈range d,u j*x^j)=(∑j∈range m,u j*x^j)+
          ∑k∈range (d-m),u (m+k)*x^(m+k) from by
         conv_lhs=>rw [show d=m+(d-m) by omega]
         exact Finset.sum_range_add _ _ _,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _=>?_))
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)

theorem compact_remainder_conditional_mean {Y:Type*}[MeasurableSpace Y]
    (W:Measure Y)[IsFiniteMeasure W](u:ℕ→Y→ℝ)(A:Set Y){m d:ℕ}{r C:ℝ}(r0:0≤r)(r1:r<1)
    (C0:0≤C)(integ:∀i,i<d→Integrable (u i) W)
    (mean:∀i,i<d→(∫y in A,|u i y| ∂W)/W.real A≤C):
    (∫y in A,compactRemainder (fun j=>u j y) m d r ∂W)/W.real A≤C*r^m/(1-r):=by
  have md(j:ℕ)(hj:j∈range (d-m)):m+j<d:=by have b:=mem_range.mp hj;omega
  have J(j:ℕ)(hj:j∈range (d-m)):IntegrableOn (fun y=>|u (m+j) y| *r^(m+j)) A W:=
    (((integ _ (md j hj)).abs).mul_const _).integrableOn
  unfold compactRemainder
  rw [integral_finsetSum _ J,Finset.sum_div]
  have term(j:ℕ)(hj:j∈range (d-m)):
      (∫y in A,|u (m+j) y| *r^(m+j) ∂W)/W.real A≤C*r^m*r^j:=by
    rw [integral_mul_const]
    calc _ = ((∫y in A,|u (m+j) y| ∂W)/W.real A)*r^(m+j):=by ring
         _ ≤ C*r^(m+j):=mul_le_mul_of_nonneg_right (mean _ (md j hj)) (pow_nonneg r0 _)
         _ = _ :=by rw [pow_add];ring
  have geom:(∑j∈range (d-m),r^j)≤1/(1-r):=by
    apply (le_div_iff₀ (sub_pos.mpr r1)).mpr
    rw [geom_sum_mul_neg]
    linarith only [pow_nonneg r0 (d-m)]
  calc _ ≤ ∑j∈range (d-m),C*r^m*r^j:=sum_le_sum term
       _ = (C*r^m)*(∑j∈range (d-m),r^j):= (Finset.mul_sum ..).symm
       _ ≤ (C*r^m)*(1/(1-r)):=mul_le_mul_of_nonneg_left geom (mul_nonneg C0 (pow_nonneg r0 _))
       _ = _:=by ring
#print axioms compact_remainder_osc
#print axioms compact_remainder_conditional_mean
end KiwiLean.R033
