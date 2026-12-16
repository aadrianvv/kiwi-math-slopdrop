import KiwiLean.R552.MesoscopicActivity

/-! # The constant-width high-activity selection in QUADRATIC/LINEAR -/

set_option autoImplicit false

open Set
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem exists_highActivity_of_le {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hreg : G.IsRegularOfDegree d)
    {U z : ℝ} (hU : 0 < U) (hz : 2*(d:ℝ)/U ≤ z) :
    ∃ x ∈ Ioo ((d:ℝ)/U) (2*(d:ℝ)/U),
      0 ≤ x*deriv (logDiscrepancy G q d) x ∧
        x*deriv (logDiscrepancy G q d) x ≤ logDiscrepancy G q d z/Real.log 2 := by
  let a := (d:ℝ)/U
  let b := 2*(d:ℝ)/U
  have ha : 0 < a := div_pos (by exact_mod_cast hd) hU
  have hba : b = 2*a := by dsimp [a,b]; ring
  have hab : a < b := by linarith only [hba,ha]
  have hb : 0 < b := ha.trans hab
  obtain ⟨x,hx,hE⟩ := exists_log_discrepancy_derivative G q d ha hab
  have hx0 : 0 < x := ha.trans hx.1
  have H := logDiscrepancy_mono G hd hn hreg (show b ∈ Ici (0:ℝ) from hb.le)
    (show z ∈ Ici (0:ℝ) from hb.le.trans hz) hz
  have hA := logDiscrepancy_nonneg G hd hn hreg ha.le
  have hLog : Real.log b-Real.log a = Real.log 2 := by
    rw [hba,Real.log_mul (by norm_num) ha.ne']
    ring
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨x,hx,?_,?_⟩
  · rw [(logDiscrepancy_hasDerivAt G q d hx0.le).deriv]
    exact mul_nonneg hx0.le (sub_nonneg.mpr (matchDerivative_ratio_le G hd hn hreg hx0))
  · rw [hE,hLog]
    exact div_le_div_of_nonneg_right (by linarith only [H,hA]) hL.le

#print axioms exists_highActivity_of_le

end KiwiLean.R552
