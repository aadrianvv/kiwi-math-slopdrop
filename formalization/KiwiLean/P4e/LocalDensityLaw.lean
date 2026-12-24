import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A density specified by its integrals on intervals interior to (0,1)
represents the entire law as soon as the endpoint masses vanish. -/
namespace KiwiLean.P4e
open Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem interior_ext (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ a b : ℝ, 0 < a → b < 1 → a < b → μ (Ico a b) = ν (Ico a b)) :
    μ.restrict (Ioo 0 1) = ν.restrict (Ioo 0 1) := by
  let u := fun n : ℕ ↦ 1 / ((n:ℝ)+1)
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have he : Ioo (0:ℝ) 1 = ⋃ n : ℕ, Ico (u n) (1-u n) := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx ↦ ?_,fun ⟨n,hn⟩ ↦
      ⟨(hu n).trans_le hn.1,hn.2.trans (sub_lt_self _ (hu n))⟩⟩
    have hl : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn⟩ := (hl.eventually_lt_const (lt_min hx.1 (sub_pos.mpr hx.2))).exists
    exact ⟨n,(lt_min_iff.mp hn).1.le, by linarith [(lt_min_iff.mp hn).2]⟩
  rw [he,Measure.restrict_iUnion_congr]
  intro n
  apply Measure.ext_of_Ico
  intro a b _
  rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Set.Ico_inter_Ico]
  rcases lt_or_ge (a ⊔ u n) (b ⊓ (1-u n)) with hab|hab
  · exact h _ _ ((hu n).trans_le le_sup_right)
      (inf_le_right.trans_lt (sub_lt_self _ (hu n))) hab
  · rw [Ico_eq_empty_of_le hab,measure_empty,measure_empty]

theorem density_of_interval_law (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ)
    (hs : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1)
    (hf : ∀ x : ℝ, 0 < x → x < 1 → 0 ≤ f x)
    (hi : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
      IntervalIntegrable f volume a b ∧ (∫ x in a..b, f x) = μ.real (Ico a b)) :
    μ = (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).restrict (Ioo 0 1) := by
  refine (Measure.restrict_eq_self_of_ae_mem hs).symm.trans (interior_ext μ _ ?_)
  intro a b ha hb hab
  obtain ⟨hI,he⟩ := hi a b ha hb hab.le
  rw [withDensity_apply _ measurableSet_Ico,restrict_Ico_eq_restrict_Ioc]
  rw [intervalIntegral.integral_of_le hab.le] at he
  rw [← ofReal_integral_eq_lintegral_ofReal hI.1, he, ofReal_measureReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hf x (ha.trans hx.1) (hx.2.trans_lt hb)

#print axioms density_of_interval_law
end
end KiwiLean.P4e
