import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic
/-! Exact geometric-series calculation for the two sources of
physical approximation error. A gain at the beginning of a dyadic
block costs O(k^-rho), whereas the linear-in-L/M temperature
perturbation costs O(sqrt(k/M)); no false logarithm is lost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Finset

def nestDist (s t:ℕ):ℕ:=s-t+(t-s)
theorem finite_geometric_bound (q:ℝ)(q0:0≤q)(q1:q<1)(n:ℕ):
    (∑j∈range n,q^j)≤1/(1-q):=by
  apply (le_div_iff₀ (sub_pos.mpr q1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg q0 _)
theorem two_sided_geometric_bound (q:ℝ)(q0:0≤q)(q1:q<1)(J t:ℕ)(ht:t≤J):
    (∑s∈range (J+1),q^nestDist s t)≤2/(1-q):=by
  have E:J+1=t+1+(J-t):=by omega
  rw [E,sum_range_add]
  have A: (∑s∈range (t+1),q^nestDist s t)=∑s∈range (t+1),q^s:=by
    calc _=∑s∈range (t+1),q^(t+1-1-s):=by
            apply sum_congr rfl;intro s hs
            congr 1;unfold nestDist;have:=mem_range.mp hs;omega
         _=_:=sum_range_reflect _ _
  have B:(∑s∈range (J-t),q^nestDist (t+1+s) t)≤∑s∈range (J-t),q^s:=by
    apply sum_le_sum;intro s _
    apply pow_le_pow_of_le_one q0 q1.le
    unfold nestDist;omega
  rw [A]
  exact (add_le_add (finite_geometric_bound q q0 q1 _) (B.trans (finite_geometric_bound q q0 q1 _))).trans_eq (by ring)
theorem dyadic_start_tail (a r:ℝ) (a0:0≤a)(ar:a<r)(r1:r≤1)(J t:ℕ)(ht:t≤J):
    (∑s∈range (J+1),a^nestDist s t*r^s)≤r^t*(2/(1-a/r)):=by
  have rp:0<r:=a0.trans_lt ar
  calc _≤∑s∈range (J+1),r^t*(a/r)^nestDist s t:=by
          apply sum_le_sum;intro s _
          let d:=nestDist s t
          have L:r^(s+d)≤r^t:=pow_le_pow_of_le_one rp.le r1 (by unfold d nestDist;omega)
          rw [pow_add] at L
          calc a^d*r^s=(a/r)^d*(r^s*r^d):=by rw [div_pow];field_simp [rp.ne']
               _≤(a/r)^d*r^t:=mul_le_mul_of_nonneg_left L (pow_nonneg (div_nonneg a0 rp.le) _)
               _=_:=mul_comm _ _
       _=_:=by rw [←mul_sum]
       _≤_:=mul_le_mul_of_nonneg_left (two_sided_geometric_bound _ (div_nonneg a0 rp.le) ((div_lt_one rp).mpr ar) J t ht)
          (pow_nonneg rp.le _)
theorem dyadic_finish_tail (a h:ℝ)(h0:0≤h)(ha:h<a)(a1:a≤1)(J t:ℕ):
    (∑s∈range (J+1),a^nestDist s t*h^(J-s))≤a^(J-t)/(1-h/a):=by
  have ap:0<a:=h0.trans_lt ha
  have A:(∑s∈range (J+1),(h/a)^(J-s))=∑s∈range (J+1),(h/a)^s:=by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun s:ℕ=>(h/a)^s) (J+1)
  calc _≤∑s∈range (J+1),a^(J-t)*(h/a)^(J-s):=by
          apply sum_le_sum;intro s hs
          let d:=nestDist s t;let e:=J-s
          have L:a^(d+e)≤a^(J-t):=pow_le_pow_of_le_one ap.le a1 (by unfold d e nestDist;omega)
          rw [pow_add] at L
          calc a^d*h^e=(a^d*a^e)*(h/a)^e:=by rw [div_pow];field_simp [ap.ne']
               _≤_:=mul_le_mul_of_nonneg_right L (pow_nonneg (div_nonneg h0 ap.le) _)
       _=a^(J-t)*(∑s∈range (J+1),(h/a)^s):=by rw [←mul_sum,A]
       _≤a^(J-t)*(1/(1-h/a)):=mul_le_mul_of_nonneg_left (finite_geometric_bound _ (div_nonneg h0 ap.le)
            ((div_lt_one ap).mpr ha) _) (pow_nonneg ap.le _)
       _=_:=by ring
theorem dyadic_endpoint_budget (h a r:ℝ)(h0:0≤h)(ha:h<a)(ar:a<r)(r1:r≤1)(J t:ℕ)(ht:t≤J):
    (∑s∈range (J+1),a^nestDist s t*(r^s+h^(J-s)))≤r^t*(2/(1-a/r))+a^(J-t)/(1-h/a):=by
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (dyadic_start_tail a r (h0.trans ha.le) ar r1 J t ht)
    (dyadic_finish_tail a h h0 ha (ar.le.trans r1) J t)
#print axioms dyadic_endpoint_budget
end KiwiLean.R007.BlockApprox
