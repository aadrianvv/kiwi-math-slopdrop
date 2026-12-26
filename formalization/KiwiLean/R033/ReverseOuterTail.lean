import KiwiLean.R033.ReverseWindowExp
import KiwiLean.R033.ExteriorRatio

/-! An exponential height tail relative to the price of any nonnegative window cap. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem reverse_outer_tail (F : FBM.{0} (1/2)) {r : ℝ} (rp : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ} {K : ℕ}, l ≤ reverseClock 0 1 → reverseClock 0 K ≤ l →
      ∀ {D : ℝ}, 0 ≤ D → ∀ u : ℝ,
      let W := reverseWindowMeasure F K
      let A := reverseWindowEvent F l 0 K (exteriorCap D)
      let H := reverseWindowHeight F l 0 K 0
      W.real (A ∩ {z | u < H z}) ≤ B * exp (-(r*u)) * W.real A := by
  obtain ⟨B,bn,price⟩ := reverse_window_exp F rp.le
  refine ⟨B,bn,?_⟩
  intro l K wide cover D dp u W A H
  have pos : 0 < W.real A := reverseWindow_mass F wide cover (exteriorCap_cont D)
    (fun t _ => exteriorCap_nonneg dp t)
  obtain ⟨I,cap⟩ := price wide cover (exteriorCap_cont D) (fun t _ => exteriorCap_nonneg dp t)
  have pay := mul_meas_ge_le_integral_of_nonneg (μ:=W.restrict A) (f:=fun z => exp (r*H z))
    (ae_of_all _ fun _ => (exp_pos _).le) I.integrableOn (exp (r*u))
  rw [measureReal_restrict_apply' (show MeasurableSet A from reverseWindowEvent_meas ..),
    inter_comm] at pay
  have inc : A ∩ {z | u < H z} ⊆ A ∩ {z | exp (r*u) ≤ exp (r*H z)} :=
    fun z hz => ⟨hz.1,exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz.2) rp.le)⟩
  apply (mul_le_mul_iff_right₀ (exp_pos (r*u))).mp
  refine (mul_le_mul_of_nonneg_left (measureReal_mono inc) (exp_pos _).le).trans
    (pay.trans (((div_le_iff₀ pos).mp cap).trans_eq ?_))
  rw [exp_neg]
  field_simp

#print axioms reverse_outer_tail
end KiwiLean.R033
