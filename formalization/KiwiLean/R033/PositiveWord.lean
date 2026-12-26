import KiwiLean.R033.FourCharts
import Mathlib.Topology.Order.Compact
/-! An explicit even word with a single lower coefficient: it works
simultaneously for both signs on the whole unit interval for every pair
of real support values c<a with a>0, not just for a symmetric law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset Set Filter Real
open scoped Topology
def evenMass (n:ℕ) (x:ℝ):ℝ:=∑i∈range n,(x^2)^i

def endWord (a c:ℝ) (m:ℕ) (x:ℝ):ℝ:=a*(1+x)*evenMass m x+(x^2)^m*(a+c*x)

theorem evenMass_nonneg (m:ℕ)(x:ℝ):0≤evenMass m x:=sum_nonneg fun i _=>pow_nonneg (sq_nonneg x) i
theorem evenMass_first (m:ℕ) (x:ℝ):1≤evenMass (m+1) x:=by
  change 1≤∑i∈range (m+1),(x^2)^i
  rw [Finset.sum_range_succ']
  simp only [pow_zero]
  linarith only [Finset.sum_nonneg (s:=range m) (fun i _=>pow_nonneg (sq_nonneg x) (i+1))]
theorem evenMass_min (m:ℕ) {x:ℝ} (xx:x^2≤1):(m:ℝ)*(x^2)^m≤evenMass m x:=by
  calc
    _=∑_i∈range m,(x^2)^m:=by simp
    _≤_:=sum_le_sum (fun i hi=>pow_le_pow_of_le_one (sq_nonneg _) xx (Nat.le_of_lt (mem_range.mp hi)))

theorem endWord_positive {a c:ℝ} (ha:0<a) (ca:c<a) (m:ℕ) (enough:0<a*(m:ℝ)+a+min c 0)
    {x:ℝ} (h:|x|≤1):0<endWord a c m x:=by
  have xb:=abs_le.mp h
  have xx:x^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr xb.2) (by linarith only [xb.1] : 0≤1+x)]
  by_cases z:x=0
  · subst x;cases m <;>simp [endWord,evenMass,Finset.sum_range_succ',ha]
  have positive:0<(x^2)^m:=pow_pos (sq_pos_of_ne_zero z) _
  change 0<a*(1+x)*evenMass m x+(x^2)^m*(a+c*x)
  by_cases sign:0≤x
  · have cst:min c 0≤c*x:=by
      rcases le_total c 0 with q|q
      · rw [min_eq_left q];simpa only [mul_one] using mul_le_mul_of_nonpos_left xb.2 q
      · rw [min_eq_right q];exact mul_nonneg q sign
    have H:0<a*(m:ℝ)+a+c*x:=by linarith only [cst,enough]
    have Q:=mul_le_mul_of_nonneg_left (evenMass_min m xx) ha.le
    have A:0≤a*x*evenMass m x:=mul_nonneg (mul_nonneg ha.le sign) (evenMass_nonneg _ _)
    nlinarith only [mul_pos positive H,Q,A]
  · have aplus:0<a+c*x:=by
      rcases le_total c 0 with q|q
      · exact add_pos_of_pos_of_nonneg ha (mul_nonneg_of_nonpos_of_nonpos q (le_of_not_ge sign))
      · nlinarith only [mul_le_mul_of_nonneg_left xb.1 q,ca]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg ha.le (by linarith only [xb.1])) (evenMass_nonneg _ _))
      (mul_pos positive aplus)

theorem endWord_cont (a c:ℝ) (m:ℕ):Continuous (endWord a c m):=by unfold endWord evenMass;fun_prop
theorem evenMass_cont (m:ℕ):Continuous (evenMass m):=by unfold evenMass;fun_prop
#print axioms endWord_positive
end KiwiLean.R033
