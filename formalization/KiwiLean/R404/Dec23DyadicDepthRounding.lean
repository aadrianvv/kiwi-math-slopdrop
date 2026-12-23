import KiwiLean.R404.Dec23RawGridArmPower
import Mathlib.Algebra.Order.Archimedean.Basic
/-! Remove the arbitrary dyadic origin without a power or logarithmic
loss. These comparisons are uniform in the starting depth and apply
as well to the secondary run starting just outside the protected
inner bulk ball. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real
open scoped ENNReal Classical BigOperators

theorem dyadic_depth {a R:ℕ}(a0:0<a)(fit:a≤R):∃ n:ℕ,geomGrid a n≤R ∧ R<2*geomGrid a n:=by
  have ap:0<(a:ℝ):=by exact_mod_cast a0
  have xp:1≤(R:ℝ)/a:=(one_le_div ap).mpr (by exact_mod_cast fit)
  obtain ⟨n,lo,hi⟩:=exists_nat_pow_near xp (by norm_num:(1:ℝ)<2)
  have low: (2:ℝ)^n*a≤R:=(le_div_iff₀ ap).mp lo
  have high:(R:ℝ)<(2:ℝ)^(n+1)*a:=(div_lt_iff₀ ap).mp hi
  rw [pow_succ] at high
  refine ⟨n,?_,?_⟩
  · change a*2^n≤R
    rw [mul_comm];exact_mod_cast low
  · change R<2*(a*2^n)
    have h:(R:ℝ)<2*((a:ℝ)*2^n):=by linarith only [high]
    exact_mod_cast h

theorem exponent_grid_upper {e:ℝ}(e0:0≤e){a R n:ℕ}(a0:0<a)(R0:0<R)
    (room:R≤2*geomGrid a n):
    (((2:ℝ)^e)⁻¹)^n≤(2:ℝ)^e*((a:ℝ)/R)^e:=by
  have rp:0<(R:ℝ):=by exact_mod_cast R0
  have ge:(R:ℝ)≤2*((a:ℝ)*2^n):=by exact_mod_cast room
  have ratio:1/(2:ℝ)^n≤(2*((a:ℝ)/R)):=by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) rp).mpr
    linarith only [ge]
  have powers:((2:ℝ)^n)^e=((2:ℝ)^e)^n:=by
    rw [←Real.rpow_natCast 2 n,←Real.rpow_mul (by norm_num:(0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num:(0:ℝ)≤2),Real.rpow_natCast]
  calc _=(1/(2:ℝ)^n)^e:=by rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,powers,one_div,inv_pow]
       _≤(2*((a:ℝ)/R))^e:=Real.rpow_le_rpow (by positivity) ratio e0
       _=_:=Real.mul_rpow (by norm_num) (div_nonneg (by positivity) rp.le)

theorem exponent_grid_gap {u v:ℝ}(lt:u<v):
    ((2:ℝ)^v)⁻¹<((2:ℝ)^u)⁻¹ :=
  inv_lt_inv₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _) |>.mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) lt)

theorem mul_depth_exponents {d h a b:ℝ}(dp:0<d)(hp:0<h):
    d^(-a)*(d/h)^b=d^(-(a-b))*h^(-b):=by
  rw [Real.div_rpow dp.le hp.le,Real.rpow_neg hp.le]
  calc _=(d^(-a)*d^b)*(h^b)⁻¹:=by ring
       _=_:=by rw [←Real.rpow_add dp,show -a+b= -(a-b) by ring]

#print axioms dyadic_depth
#print axioms exponent_grid_upper
#print axioms mul_depth_exponents
end KiwiLean.R404.Triangular.ArmMenger