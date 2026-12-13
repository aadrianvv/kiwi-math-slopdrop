import KiwiLean.P5a.CrossingHits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Local two-hit control on a fixed crossing. A first hit followed by
a second forces a small fresh displacement. The sign of this crossing
may be prescribed: its cost is at most 2 if the target is above the
start and exiting upwards has probability at least 1/2 there. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsFiniteMeasure ν]
  {i j T : ℕ} {d K : ℝ} {E F B : Set Ξ} {Y : Ξ → ℝ}

/-- E is the first trial and F the second, with sign and pre-exit
conditions included in both. B forgets the sign condition on E. -/
theorem fresh_joint (hd : 0 ≤ d) (_hk : 0 ≤ K)
    (ht : ν.real B ≤ 2 * ν.real E)
    (hi : IndepSet B (Y ⁻¹' Set.Icc (-(d/√(T:ℝ))) (d/√(T:ℝ))) ν)
    (hs : E ∩ F ⊆ B ∩ Y ⁻¹' Set.Icc (-(d/√(T:ℝ))) (d/√(T:ℝ)))
    (hu : ∀ a b : ℝ, a ≤ b →
      ν.real (Y ⁻¹' Set.Icc a b) ≤ K * lag i j * volume.real (Set.Icc a b)) :
    ν.real (E ∩ F) ≤ (4*d*K) / √(T:ℝ) * ν.real E * lag i j := by
  let w := d / √(T:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hh := hu (-w) w (neg_le_self hw)
  rw [volume_real_Icc_of_le (neg_le_self hw)] at hh
  have he : ν.real (B ∩ Y ⁻¹' Set.Icc (-w) w) =
      ν.real B * ν.real (Y ⁻¹' Set.Icc (-w) w) := by
    rw [measureReal_def,hi.measure_inter_eq_mul,ENNReal.toReal_mul]
    rfl
  refine (measureReal_mono hs).trans (he.le.trans ?_)
  refine (mul_le_mul ht hh measureReal_nonneg
    (mul_nonneg (by norm_num) measureReal_nonneg)).trans_eq ?_
  unfold w
  ring

omit [IsFiniteMeasure ν] in
/-- Average the fresh-window bounds over any finite set of sign strings
and independent auxiliary labels. No estimate deteriorates with the
number of possible strings. -/
theorem joint_average {ι : Type*} {s : Finset ι} {w f g : ι → ℝ}
    (hw : ∀ z ∈ s, 0 ≤ w z)
    (hf : ν.real E = ∑ z ∈ s, w z * f z)
    (hg : ν.real (E ∩ F) ≤ ∑ z ∈ s, w z * g z)
    (h : ∀ z ∈ s, g z ≤ K / √(T:ℝ) * f z * lag i j) :
    ν.real (E ∩ F) ≤ K / √(T:ℝ) * ν.real E * lag i j := by
  rw [hf,mul_sum,sum_mul]
  refine hg.trans (sum_le_sum fun z hz ↦ ?_)
  exact (mul_le_mul_of_nonneg_left (h z hz) (hw z hz)).trans_eq (by ring)

#print axioms fresh_joint
#print axioms joint_average
end
end KiwiLean.P5a.Crossing
