import KiwiLean.R007.PhysicalDepthComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Change a dyadic decay power to the actual physical Gaussian wall, 
including the extra integer at the right edge. The amplitude loss is a
single constant 1/r independent of k and m. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockApprox
open Real KiwiLean.R007.Gaussian

theorem physical_floor_exponential {r d:ℝ}{j:ℕ}(rp:0<r)(r1:r≤1)(F:⌊d⌋₊≤j):
    r^j≤(1/r)*exp (log r*d):=by
  have log0:log r≤0:=log_nonpos rp.le r1
  have less:d<(j:ℝ)+1:=(Nat.lt_floor_add_one d).trans_le (by linarith only [show (⌊d⌋₊:ℝ)≤j by exact_mod_cast F])
  have ex:log r*(j:ℝ)≤log r*d-log r:=by
    linarith only [mul_le_mul_of_nonpos_left less.le log0]
  have P:r^j=exp (log r*(j:ℝ)):=by rw [mul_comm,Real.exp_nat_mul,Real.exp_log rp]
  rw [P];calc _≤exp (log r*d-log r):=exp_le_exp.mpr ex
              _=(1/r)*exp (log r*d):=by rw [exp_sub,exp_log rp];ring

theorem physical_end_wall {m k:ℕ}(kp:0<k)(km:k≤m+1){r:ℝ}(rp:0<r)(r1:r≤1):
    r^(packetDepth (Nat.log 2 m) (Nat.log 2 (min k m)))≤
        (1/r)*exp (log r*endDepth (log ((m:ℝ)+1)) (log (k:ℝ))):=by
  apply physical_floor_exponential rp r1
  by_cases inside:k≤m
  · rw [min_eq_left inside];exact physical_floor_depth kp inside
  · have eq:k=m+1:=by omega
    subst k
    simp only [Nat.cast_add,Nat.cast_one,endDepth,sub_self]
    have t:0≤log ((m:ℝ)+1):=log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) m])
    rw [min_eq_right t,Nat.floor_zero];exact Nat.zero_le _

theorem physical_rate_small {r:ℝ}(above:1/sqrt 2≤r)(r1:r≤1):0≤-log r ∧ -log r≤1/2:=by
  have sr:0<sqrt (2:ℝ):=by positivity
  have pos:0<r:=(one_div_pos.mpr sr).trans_le above
  refine ⟨neg_nonneg.mpr (log_nonpos pos.le r1),?_⟩
  have L:=log_le_log (one_div_pos.mpr sr) above
  rw [one_div,log_inv,log_sqrt (by norm_num)] at L
  have Q:log 2≤1:=(log_le_iff_le_exp (by norm_num)).mpr (by linarith only [Real.add_one_le_exp (1:ℝ)])
  linarith only [L,Q]

#print axioms physical_end_wall
#print axioms physical_rate_small
end KiwiLean.R007.BlockApprox
