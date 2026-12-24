import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Convert a fixed failure factor per (1024-adic) annulus into a power
of the ratio of the actual two radii, with the integer rounding retained. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Real

theorem annular_failure_polynomial {q : ℝ} (qp : 0<q) (qs : q<1) :
    ∃ k : ℝ, 0<k ∧ ∀ {b N : ℕ}, 0<b → b≤N →
      q^(Nat.log 1024 (N/b)) ≤ q⁻¹*((b:ℝ)/(N:ℝ))^k := by
  let k := -Real.log q/Real.log 1024
  have large : 0<Real.log 1024 := Real.log_pos (by norm_num)
  have kp : 0<k := div_pos (neg_pos.mpr (Real.log_neg qp qs)) large
  have scale : (1024:ℝ)^(-k) = q := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    calc
      _ = Real.exp (Real.log q) := by
        congr 1
        dsimp [k]
        field_simp [large.ne']
      _ = q := Real.exp_log qp
  refine ⟨k,kp,?_⟩
  intro b N bp cover
  let m := Nat.log 1024 (N/b)
  have a : N < 1024^(m+1)*b :=
    (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_pow_succ_log_self (by norm_num : 1<1024) (N/b))
  have bpos : (0:ℝ)<b := by exact_mod_cast bp
  have Npos : (0:ℝ)<N := by exact_mod_cast bp.trans_le cover
  have cap : (N:ℝ)/(b:ℝ) ≤ (1024:ℝ)^(m+1) :=
    (div_le_iff₀ bpos).mpr (by exact_mod_cast a.le)
  have r := Real.rpow_le_rpow_of_nonpos (div_pos Npos bpos) cap (neg_nonpos.mpr kp.le)
  have poweq : ((1024:ℝ)^(m+1))^(-k)=q^(m+1) := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1024),mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1024),scale]
  have reciprocal : ((N:ℝ)/(b:ℝ))^(-k) = ((b:ℝ)/(N:ℝ))^k := by
    rw [Real.rpow_neg_eq_inv_rpow,inv_div]
  rw [poweq,reciprocal] at r
  calc
    q^m = q⁻¹*q^(m+1) := by
      rw [pow_succ];field_simp
    _ ≤ q⁻¹ * ((b:ℝ)/(N:ℝ))^k := mul_le_mul_of_nonneg_left r (inv_nonneg.mpr qp.le)

#print axioms annular_failure_polynomial
end KiwiLean.R404.GPSOccupation
end
