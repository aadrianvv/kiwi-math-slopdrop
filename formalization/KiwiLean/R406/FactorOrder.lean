import KiwiLean.R406.FactorProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! From growth of order less than one to an ordered genus-zero product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

def BelowOrderOne (g : ℂ → ℂ) : Prop :=
  ∃ ρ R : ℝ, ρ < 1 ∧ ∀ z, R ≤ ‖z‖ → ‖g z‖ ≤ Real.exp (‖z‖ ^ ρ)

theorem BelowOrderOne.minimal {g : ℂ → ℂ} (h : BelowOrderOne g)
    (cont : Continuous g) (origin : g 0 ≠ 0) : MinimalType g := by
  obtain ⟨ρ,R,lt,H⟩ := h
  intro ε ep
  obtain ⟨T,bt⟩ := eventually_atTop.1
    ((tendsto_rpow_neg_atTop (sub_pos.mpr lt)).eventually (gt_mem_nhds ep))
  obtain ⟨K,bk⟩ := (isCompact_closedBall (0:ℂ) (max R (max T 1))).exists_bound_of_continuousOn
    cont.continuousOn
  have gp := norm_pos_iff.mpr origin
  obtain ⟨M,mp,mb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (max 1 K / ‖g 0‖)))).exists
  have bound : max 1 K ≤ ‖g 0‖ * Real.exp M := by
    rw [mul_comm]
    exact (div_le_iff₀ gp).mp mb
  refine ⟨M,mp,fun z => ?_⟩
  rw [Real.exp_add,←mul_assoc]
  rcases le_total ‖z‖ (max R (max T 1)) with small|large
  · exact (bk z (mem_closedBall_zero_iff.mpr small)).trans ((le_max_right _ _).trans
      (bound.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity)))))
  obtain ⟨leR,leT,le1⟩ := (show R ≤ ‖z‖ ∧ T ≤ ‖z‖ ∧ 1 ≤ ‖z‖ by simpa using large)
  have b : ‖z‖ ^ ρ ≤ ε * ‖z‖ := by
    have d := mul_le_mul_of_nonneg_right (show ‖z‖ ^ (-(1 - ρ)) < ε from bt _ leT).le
      (norm_nonneg z)
    rwa [← Real.rpow_add_one (by linarith : 0 < ‖z‖).ne', show -(1-ρ)+1 = ρ by ring] at d
  exact (H z leR).trans ((Real.exp_le_exp.mpr b).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le ((le_max_left _ _).trans bound)))

end KiwiLean.R406
