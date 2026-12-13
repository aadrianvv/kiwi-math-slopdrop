import KiwiLean.P5e.AnchorInsert

/-! Entrance of each greedy piece yields an anchored base chain.
The law of a stopped piece is used here, not a simultaneous pathwise
strong-Markov assertion at all times. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart
open scoped NNReal ENNReal
noncomputable section

variable {μ : Measure Path} {τ : Path → ℝ≥0∞}

theorem entrance_steps (P : Pieces μ (parts entrance))
    (hs : ∀ᵐ x ∂μ, x 0 = 0) (hf : ∀ᵐ x ∂μ, entrance x ≠ ∞) :
    ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps entrance x := by
  let S := {p : Stopped | p.2 p.1 ∈ Q}
  have hm : MeasurableSet S := Q_closed.measurableSet.preimage
    (show Measurable (fun p : Stopped ↦ p.2 p.1) by fun_prop)
  have he : ∀ᵐ x ∂μ, parts entrance 0 x ∈ S := by
    filter_upwards [hf] with x hx
    change x (min (entrance x).toNNReal (entrance x).toNNReal) ∈ Q
    rw [min_self]
    exact hit_mem Q_closed hx
  have hh : ∀ᵐ x ∂μ, ∀ i, parts entrance i x ∈ S :=
    ae_all_iff.mpr fun i ↦ (P.same i).symm.ae_mem_snd hm he
  filter_upwards [hs,hh] with x hx h
  refine ⟨hx,fun i c ↦ ?_⟩
  have hi : 1 ≤ (parts entrance i x).2 (parts entrance i x).1 c := h i c
  have hg := records_part entrance hx i
  have hcoord := hg.coord _ le_rfl c
  rw [hg.1] at hcoord
  rw [hcoord,add_comm]
  exact add_le_add hi le_rfl

theorem anchored_one (P : Pieces μ (parts τ)) (h : ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps τ x) :
    normalized μ (parts τ) (anchoredPay 1) 1 = 1 := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  have he : (∫ x, clipped (parts τ) (anchoredPay 1) 1 0 x ∂μ) = ∫ _ : Path, (1:ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    exact min_eq_right (by simpa only [Nat.cast_one] using hx.2.base hx.1 1)
  unfold normalized meanClip
  rw [he,integral_const,probReal_univ,one_smul,div_one]

theorem normalized_score (hs : ∀ᵐ x ∂μ, x 0 = 0) (τ : Path → ℝ≥0∞) (k : ℕ) (H : ℝ) :
    normalized μ (parts τ) (anchoredPay k) H =
      (∫ x, min (score x 0 (clock τ x k) : ℝ) H ∂μ) / H := by
  unfold normalized meanClip clipped
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [reward_score τ hx,clock_zero,zero_add]

#print axioms entrance_steps
#print axioms anchored_one
#print axioms normalized_score
end
end KiwiLean.P5e.Bonus