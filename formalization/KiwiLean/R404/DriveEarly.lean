import KiwiLean.R404.DriveAlarmFit

/-! Recover a physical time from a discount known with
absolute uncertainty e. Bias the estimate towards earlier times
so all driving samples remain inside the physical interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def early (v e : ℝ) := max 0 (-log (v+e))

theorem early_bound {v e t T τ : ℝ} (tp : 0 ≤ t) (tt : t ≤ T) (p : 0 ≤ τ)
    (close : |v - exp (-τ)| ≤ e) :
    0 ≤ min t (early v e) ∧ min t (early v e) ≤ min t τ ∧
      min t τ - min t (early v e) ≤ 2*e / exp (-T) := by
  obtain ⟨low,high⟩ := abs_le.mp close
  have pos : 0 < v+e := by linarith only [low,exp_pos (-τ)]
  have short : early v e ≤ τ := by
    refine max_le p ?_
    have a := log_le_log (exp_pos (-τ)) (by linarith only [low] : exp (-τ) ≤ v+e)
    rw [log_exp] at a
    linarith
  have le : min t (early v e) ≤ min t τ := min_le_min le_rfl short
  refine ⟨le_min tp (le_max_left _ _),le,?_⟩
  rcases le_total t (early v e) with done|mid
  · rw [min_eq_left done,min_eq_left (done.trans short),sub_self]
    exact div_nonneg (mul_nonneg (by norm_num) ((abs_nonneg _).trans close)) (exp_pos _).le
  rw [min_eq_right mid] at le ⊢
  let s := min t τ
  have b : exp (-early v e) ≤ v+e := by
    rw [← log_le_log_iff (exp_pos _) pos,log_exp]
    exact neg_le.mpr (le_max_right _ _)
  have a : exp (-τ) ≤ exp (-s) := exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  have small : exp (-T) ≤ exp (-s) :=
    exp_le_exp.mpr (neg_le_neg ((min_le_left _ _).trans tt))
  have inc := mul_le_mul_of_nonneg_right (add_one_le_exp (s-early v e)) (exp_pos (-s)).le
  rw [← exp_add,show s-early v e + -s = -early v e by ring] at inc
  rw [le_div_iff₀ (exp_pos _)]
  change (s-early v e)*exp (-T) ≤ 2*e
  linarith only [inc,b,a,high,mul_le_mul_of_nonneg_left small (sub_nonneg.mpr le)]

#print axioms early_bound

end
end KiwiLean.R404.Triangular.Drive
