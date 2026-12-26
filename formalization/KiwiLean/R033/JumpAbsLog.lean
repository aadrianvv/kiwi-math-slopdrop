import KiwiLean.R033.JumpSymbolBudget

/-! On a principal half-period the logarithmic series converges absolutely with an integrable sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jump_abs_gap {h s : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) (sp : 0 < s) (s1 : s ≤ 1) :
    s^2 / 8 ≤ 1 - |jumpSymbol h s| := by
  have g := jumpSymbol_gap hp (by linarith) sp s1
  have le := (abs_le.mp (jumpSymbol_error hp s)).1
  rw [abs_of_pos sp] at le
  have pos := inv_pos.mpr (cosh_pos (π*s))
  rw [le_sub_comm,abs_le]
  constructor <;> nlinarith [mul_le_mul hh s1 sp.le (by norm_num : (0:ℝ) ≤ 1/2)]

theorem jump_abs_lt {h s : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) (hs : s ∈ Ioc 0 (π/h)) :
    |jumpSymbol h s| < 1 := by
  rcases le_total s 1 with lo|hi
  · exact sub_pos.mp (lt_of_lt_of_le (by have := hs.1; positivity)
      (jump_abs_gap hp hh hs.1 lo))
  refine (jumpSymbol_decay hp hs.1 ((le_div_iff₀' hp).mp hs.2)).trans_lt ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

theorem jump_abs_log_int {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) :
    IntegrableOn (fun s => -log (1 - |jumpSymbol h s|)) (Ioc 0 (π/h)) := by
  have hi := (traceBudget_int.mono_set (show Ioc (0:ℝ) (π/h) ⊆ Ioi 0 from
    fun _ e => e.1)).add (integrableOn_const (C:=(1:ℝ)) measure_Ioc_lt_top.ne)
  refine hi.mono' (measurable_const.sub (jumpSymbol_cont hp).abs.measurable).log.neg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have sm := jump_abs_lt hp hh hs
  have nn := log_nonpos (sub_nonneg.mpr sm.le) (sub_le_self 1 (abs_nonneg _))
  have cost : |traceRemainder (|jumpSymbol h s|)| ≤ traceBudget s := by
    rcases le_total s 1 with lo|hi
    · exact traceBudget_low hs.1 lo (by rw [abs_abs]; exact sm.le) (jump_abs_gap hp hh hs.1 lo)
    exact traceBudget_high hi (by rw [abs_abs]; exact jumpSymbol_decay hp hs.1 ((le_div_iff₀' hp).mp hs.2))
  change ‖-log (1 - |jumpSymbol h s|)‖ ≤ traceBudget s + 1
  rw [Real.norm_of_nonneg (neg_nonneg.mpr nn)]
  have he := (abs_le.mp cost).2
  unfold traceRemainder at he
  linarith

#print axioms jump_abs_log_int
end KiwiLean.R033
