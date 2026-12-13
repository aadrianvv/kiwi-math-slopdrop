import KiwiLean.P5e.AnchorBlocks

/-! The success condition for the 32 blocks can be tested after
stopping at the last of their entrance times. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart
open scoped NNReal ENNReal
noncomputable section

def inserted (H M : ℝ) : Set Stopped :=
  {p | 4*H ≤ (score p.2 0 p.1 : ℝ) ∧ p ∈ capped (32*M)}

theorem inserted_meas (H M : ℝ) : MeasurableSet (inserted H M) := by
  have hm : Measurable (fun p : Stopped ↦ (score p.2 0 p.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
      (measurable_score measurable_snd (s := fun _ ↦ 0) measurable_const measurable_fst)
  exact (measurableSet_le measurable_const hm).inter (capped_meas _)

theorem score_clip (x : Path) (T : ℝ≥0) : score (clip x T) 0 T = score x 0 T := by
  apply le_antisymm
  · rcases score_spec (clip x T) 0 T with hz|ha
    · exact hz.le.trans (Nat.zero_le _)
    exact (ha.reindex (φ := id) (y := x) monotone_id 0 (by
      intro u _ hu c
      simp only [id_eq,clip_apply,min_eq_left hu,Pi.zero_apply,add_zero])).le_score
  rcases score_spec x 0 T with hz|ha
  · exact hz.le.trans (Nat.zero_le _)
  exact (ha.reindex (φ := id) (y := clip x T) monotone_id 0 (by
    intro u _ hu c
    simp only [id_eq,clip_apply,min_eq_left hu,Pi.zero_apply,add_zero])).le_score

theorem insertion_iff_stopped (τ : Path → ℝ≥0∞) (k : ℕ) (H M : ℝ) (x : Path) :
    x ∈ Insertion τ k H M ↔
      (clock τ x (32*k),clip x (clock τ x (32*k))) ∈ inserted H M := by
  let T := clock τ x (32*k)
  change 4*H ≤ (score x 0 T : ℝ) ∧ (∀ t ≤ T, ∀ c, |x t c| ≤ 32*M) ↔
    4*H ≤ (score (clip x T) 0 T : ℝ) ∧ (∀ t ≤ T, ∀ c, |clip x T t c| ≤ 32*M)
  rw [score_clip]
  apply and_congr_right
  intro _
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [clip_apply,min_eq_left ht]

theorem insertion_iff_part {τ σ : Path → ℝ≥0∞} {x : Path} {k : ℕ} (H M : ℝ)
    (ht : (σ x).toNNReal = clock τ x (32*k)) :
    x ∈ Insertion τ k H M ↔ stopPart σ x ∈ inserted H M := by
  rw [insertion_iff_stopped,stopPart,ht]

#print axioms insertion_iff_stopped
#print axioms insertion_iff_part
end
end KiwiLean.P5e.Bonus