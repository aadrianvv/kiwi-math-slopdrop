import KiwiLean.P4b.FBMLamperti
import KiwiLean.P4b.LampertiBlock

/-! Exact zero-barrier probabilities on every positive original-time window. -/
namespace KiwiLean.P4b.FBM
open Real MeasureTheory Set
noncomputable section

variable {h : ℝ} (F : FBM h) {r T : ℝ}

theorem area_window (hh : 0 < h) (hr : 0 < r) (ht : r ≤ T) :
    F.μ.real {ω | ∀ t ∈ Icc r T, F.area ω t ≤ 0} =
      survival (F.toLamperti hh).samples (F.toLamperti hh).μ (log (T/r)) := by
  have hp := hr.trans_le ht
  have he : log (T/r) = log T - log r := Real.log_div hp.ne' hr.ne'
  rw [he, ← (F.toLamperti hh).translated_zero (log r)
    (sub_nonneg.mpr (Real.log_le_log hr ht)), add_sub_cancel]
  apply congrArg F.μ.real
  ext ω
  constructor
  · intro hω s hs
    have hl := Real.exp_le_exp.mpr hs.1
    have hu := Real.exp_le_exp.mpr hs.2
    rw [exp_log hr] at hl
    rw [exp_log hp] at hu
    exact mul_nonpos_of_nonneg_of_nonpos (weight_pos hh s).le (hω _ ⟨hl,hu⟩)
  · intro hω t ht'
    have hpos := hr.trans_le ht'.1
    have ha := hω (log t) ⟨Real.log_le_log hr ht'.1, Real.log_le_log hpos ht'.2⟩
    change weight h (log t) * F.area ω (exp (log t)) ≤ 0 at ha
    rw [exp_log hpos] at ha
    exact le_of_not_gt fun h' ↦ (mul_pos (weight_pos hh _) h').not_ge ha

#print axioms area_window
end
end KiwiLean.P4b.FBM
