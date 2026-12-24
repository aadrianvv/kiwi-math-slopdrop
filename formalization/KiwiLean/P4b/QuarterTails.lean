import KiwiLean.P4b.QuarterMoments
import KiwiLean.P4b.QuarterIncrements
import KiwiLean.P4b.QuarterAssembly

/-! Uniform polynomial tails for the anchor velocity and all the
buffered-window tangent-area tests, via one Gaussian path moment. -/
namespace KiwiLean.P4b.FBM
open MeasureTheory ProbabilityTheory Set Real Quarter
open scoped unitInterval
noncomputable section

variable (F : FBM (1/2))

theorem local_tail (q : ℕ) {M a : ℝ} (hm : 0 < M) (ha : 0 ≤ a) :
    F.μ.real {ω | ¬localOK (fun t ↦ F.B t ω) (F.area ω) a M} ≤ F.localMoment q / M^q := by
  let S : Set C(I, ℝ) := {f | M/3 < ‖f‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  refine le_trans (b := F.μ.real (F.future a 3 ⁻¹' S)) (measureReal_mono ?_) ?_
  · intro ω hω
    change M/3 < ‖F.future a 3 ω‖
    change ¬localOK (fun t ↦ F.B t ω) (F.area ω) a M at hω
    exact lt_of_not_ge (fun hn ↦ hω
      (F.local_guard ω hm.le (F.future a 3 ω) (fun _ ↦ rfl) hn))
  rw [F.future_law (by norm_num) ha hs]
  exact F.block_tail q hm

theorem small_tails : Quarter.SmallTails (fun ω t ↦ F.B t ω) F.area F.μ := by
  intro q _
  refine ⟨max (Dyadic.moment q * 2^q) (F.localMoment q),
    (F.localMoment_nonneg q).trans (le_max_right _ _),?_⟩
  intro N k hN hk M hm
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have ha : 0 ≤ (k:ℝ)-1 := by
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith [(mem_sites hk).1]
  exact ⟨(F.endpoint_tail q hN hk hp).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
    (F.local_tail q hp ha).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

#print axioms small_tails
end
end KiwiLean.P4b.FBM
