import KiwiLean.R007.GeometricZoneTail
import Mathlib.Analysis.SpecificLimits.Basic
/-! An increasing sequence of caps that already contains the observed endpoints at
its initial index, paired with a shrinking nonzero pin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
def markPinSize (n:ℕ):ℝ:=1/((n:ℝ)+2)
theorem mark_pin_size (n:ℕ):0<markPinSize n ∧ markPinSize n≤1/2:=by
  constructor
  · dsimp [markPinSize];positivity
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
def markError (n m:ℕ) (c d D η:ℝ):ℝ:=exp (c*D*exp (-η)^(n+m)/(1-exp (-η)))-1+d*markPinSize n

theorem mark_error_price (m:ℕ) {c d D η:ℝ} (hc:0≤c) (hd:0≤d) (hD:0≤D) (he:0<η):
    (∀n,0≤markError n m c d D η) ∧ Tendsto (fun n=>markError n m c d D η) atTop (𝓝 0):=by
  let q:=exp (-η)
  have q0:0<q:=exp_pos _
  have q1:q<1:=exp_lt_one_iff.mpr (neg_lt_zero.mpr he)
  have lim:Tendsto markPinSize atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
  constructor
  · intro n
    exact add_nonneg (sub_nonneg.mpr (one_le_exp (div_nonneg (mul_nonneg (mul_nonneg hc hD)
      (pow_nonneg q0.le _)) (sub_nonneg.mpr q1.le)))) (mul_nonneg hd (mark_pin_size n).1.le)
  · have pn:Tendsto (fun n:ℕ=>q^(n+m)) atTop (𝓝 0):=by
      simpa only [pow_add,zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).mul_const (q^m)
    have g:=((pn.const_mul (c*D)).div_const (1-q)).rexp
    simpa only [markError,q,Function.comp_def,mul_zero,zero_div,exp_zero,sub_self,add_zero] using
      (g.sub_const 1).add (lim.const_mul d)
#print axioms mark_error_price
end KiwiLean.R007.Gaussian
