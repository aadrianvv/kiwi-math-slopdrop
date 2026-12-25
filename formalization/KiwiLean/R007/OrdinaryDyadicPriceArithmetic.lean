import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Constants for summing the true Gibbs sign-event escape on dyadic wall
heights. The changing conditional measure costs a controlled power, paid
by choosing a strictly larger available moment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

theorem dyadic_height_growth {α:ℝ}{N:ℕ}(leN:α≤N)(k:ℕ):
    (1+(2:ℝ)^k)^α≤(2:ℝ)^N*((2:ℝ)^N)^k:=by
  have K:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  calc _≤(1+(2:ℝ)^k)^(N:ℝ):=rpow_le_rpow_of_exponent_le (by linarith only [K]) leN
       _=(1+(2:ℝ)^k)^N:=rpow_natCast _ _
       _≤(2*2^k:ℝ)^N:=pow_le_pow_left₀ (by positivity) (by linarith only [K]) N
       _=_:=by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k N]

theorem dyadic_inverse_height {B:ℝ}(_bp:0<B)(p k:ℕ):
    (1:ℝ)/((2:ℝ)^k/B)^p=B^p/((2:ℝ)^p)^k:=by
  rw [div_pow,one_div_div,←pow_mul,←pow_mul,Nat.mul_comm k p]

theorem dyadic_excursion_moment {b:ℝ}(sq:b^2=(2:ℝ)⁻¹){p:ℕ}(hp:2≤p):
    2*b^(2*p)<1:=by
  rw [pow_mul,sq,inv_pow]
  have h:1<(2:ℝ)^p/2:=by
    apply (lt_div_iff₀ (by norm_num:0<(2:ℝ))).mpr
    have h4:(2:ℝ)^2≤2^p:=pow_le_pow_right₀ (by norm_num) hp
    norm_num at h4
    linarith only [h4]
  rw [←div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr (by linarith)
#print axioms dyadic_height_growth
#print axioms dyadic_inverse_height
#print axioms dyadic_excursion_moment
end KiwiLean.R007.Gaussian
