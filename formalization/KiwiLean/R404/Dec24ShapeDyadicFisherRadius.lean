import KiwiLean.R404.Dec24ShapeDyadicScale
import Mathlib.Algebra.Order.Archimedean.Basic
/-! A true integer Fisher radius 4s close to any small fixed fraction
of a real mesh; it is simultaneously a dyadic cutoff for the unmarked
short-shell estimate. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter
open scoped Real
theorem dyadic_fisher_radius {η R:ℝ} (ηp:0<η)(η1:η≤1)(large:4≤η*R):
    ∃N s:ℕ,0<s ∧ 4*s=2^N ∧ (2:ℝ)^N≤η*R ∧ η*R≤2*((4*s:ℕ):ℝ) ∧ ((4*s:ℕ):ℝ)≤R:=by
  obtain ⟨N,lo,hi⟩:=exists_nat_pow_near (by linarith only [large]:1≤η*R) (by norm_num : (1:ℝ)<2)
  have N2:2≤N:=by
    by_contra ht
    have le:N+1≤2:=by omega
    have pow:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) le
    norm_num at pow
    linarith only [large,hi,pow]
  let s:ℕ:=2^(N-2)
  have sp:0<s:=by dsimp [s];positivity
  have eq:4*s=2^N:=by change 2^2*2^(N-2)=2^N;rw [←pow_add];congr 1;omega
  have eqr:((4*s:ℕ):ℝ)=(2:ℝ)^N:=by simpa using congrArg (fun z:ℕ=>(z:ℝ)) eq
  have Rp:0<R:=(mul_pos_iff_of_pos_left ηp).mp (by linarith only [large])
  refine ⟨N,s,sp,eq,lo,?_,?_⟩
  · rw [eqr];simpa only [pow_succ,mul_comm (2:ℝ)] using hi.le
  · rw [eqr];exact lo.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right η1 Rp.le)

theorem scaled_terminal_zero_power {d r R η:ℝ} (rp:0<r)(Rp:0<R)(ηp:0<η)(dp:0≤d)
    (cover:η*R≤2*r):R^d*r^(-d)≤(2/η)^d:=by
  rw [Real.rpow_neg rp.le,←div_eq_mul_inv,←Real.div_rpow Rp.le rp.le]
  apply Real.rpow_le_rpow (by positivity) _ dp
  apply (div_le_div_iff₀ rp ηp).mpr
  linarith only [cover]

#print axioms dyadic_fisher_radius
#print axioms scaled_terminal_zero_power
end KiwiLean.R404.Shape
end
