import KiwiLean.S0005.ConeRecords
import KiwiLean.S0005.CutLocalProof
import KiwiLean.S0005.CutWedge
import KiwiLean.S0005.CutInitial

/-! # A positive probability of an initial cut with a fixed incoming wedge -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ}

theorem wedged_local (h : Brownian μ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ a : ℝ, 1 ≤ a ∧ ∃ A : Set Curve,
      MeasurableSet A ∧ 0 < mass μ W A ∧
      ∀ p ∈ A, Continuous p → p 0 = 0 →
        ∃ t ∈ Ioo (0:ℝ) 1, (∀ u ∈ Icc 0 t, ‖p u‖ ≤ a) ∧
          (2*a ≤ ‖p 1‖ ∧ ‖p 1‖ ≤ 4*a) ∧ divides p t ∧
          ∀ u ∈ Icc 0 t, Ends.wedge K (p t - p u) := by
  obtain ⟨P,g⟩ := Plan.exists_good h
  obtain ⟨K,hK⟩ := P.launch_pos h g
  let a := 2*(K:ℝ)+2
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α:=ℝ) K]
  refine ⟨10*Real.sqrt P.B + 100,by positivity,a,ha,P.launch K a,P.launch_meas ..,hK,?_⟩
  rintro p ⟨⟨f,first⟩,last⟩ hp hz
  obtain ⟨t,ht,H⟩ := P.compact hp f
  refine ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_,
    terminal_bounds hp hz (Nat.cast_nonneg K) rfl first last,
    preserves hp ht H (zero_le_one.trans ha) last,?_⟩
  · intro u hu
    exact (first_arc hp hz first (t:=u) ⟨hu.1,by linarith [hu.2,ht.2]⟩).trans
      (le_add_of_nonneg_right (by norm_num))
  intro u hu
  refine ⟨?_,Plan.wedge hp ht H u hu⟩
  rcases hu.2.eq_or_lt with rfl|e
  · simp
  have k := Plan.left_pos hp ht H (u:=t-u) ⟨sub_pos.mpr e,sub_le_self _ hu.1⟩
  rw [L,sub_sub_cancel] at k
  exact k.le

#print axioms wedged_local
end KiwiLean.S0005.Cut
