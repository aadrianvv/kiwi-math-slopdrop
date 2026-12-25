import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Radius-only algebra for the normalized conformal room estimates -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real
def coreBound (r : ℝ) := 2048*(1-r)^(-(1024:ℝ))
def coreDepth (r : ℝ) := (1-r)^(1024:ℝ)/1024

theorem growth_at {R q t : ℝ} {a : ℂ} (rp : 0<R) (q1 : q<1) (tq : t≤q)
    (raw : ‖a‖ ≤ 2048*R*(1-t)^(-(1024:ℝ))) :
    ‖a/(R:ℂ)‖ ≤ coreBound q := by
  have tail := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr q1) (sub_le_sub_left tq 1) (by norm_num : -(1024:ℝ) ≤ 0)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,div_le_iff₀ rp]
  exact raw.trans ((mul_le_mul_of_nonneg_left tail (mul_nonneg (by norm_num) rp.le)).trans_eq (by unfold coreBound; ring))

theorem depth_at {R r t c : ℝ} (rp : 0<R) (hr : r<1) (ht : t≤r)
    (raw : R/1024*(1-t)^(1024:ℝ) ≤ c) : coreDepth r * R ≤ c := by
  have order := Real.rpow_le_rpow (sub_nonneg.mpr hr.le) (sub_le_sub_left ht 1) (by norm_num : (0:ℝ) ≤ 1024)
  exact (show coreDepth r * R = R/1024*(1-r)^(1024:ℝ) by unfold coreDepth; ring).le.trans
    ((mul_le_mul_of_nonneg_left order (div_nonneg rp.le (by norm_num))).trans raw)

theorem scale_lower {R d h c : ℝ} {a b : ℂ} (rp : 0<R) (dn : 0≤d)
    (dep : h*R≤c) (raw : d*c≤2*dist a b) : d*h≤2*dist (a/(R:ℂ)) (b/(R:ℂ)) := by
  rw [dist_eq_norm,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,
    ← dist_eq_norm,← mul_div_assoc,le_div_iff₀ rp,mul_assoc]
  exact (mul_le_mul_of_nonneg_left dep dn).trans raw

#print axioms scale_lower
end KiwiLean.R404.RingTransfer
