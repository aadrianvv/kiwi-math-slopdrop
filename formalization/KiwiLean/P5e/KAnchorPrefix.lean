import KiwiLean.P5e.KAnchorBlocks

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

variable (Q : Direction d)

def inserted (H M : ℝ) : Set (Stopped d) :=
  {p | 4*H ≤ (score Q p.2 0 p.1 : ℝ) ∧ p ∈ capped (32*M)}

theorem inserted_meas (H M : ℝ) : MeasurableSet (inserted Q H M) := by
  have hm : Measurable (fun p : Stopped d ↦ (score Q p.2 0 p.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
      (measurable_score Q measurable_snd (s := fun _ ↦ 0) measurable_const measurable_fst)
  exact (measurableSet_le measurable_const hm).inter (capped_meas (d := d) _)

theorem score_clip (x : Path d) (T : ℝ≥0) : score Q (clip x T) 0 T = score Q x 0 T := by
  apply le_antisymm
  · rcases score_spec Q (clip x T) 0 T with hz|ha
    · exact hz.le.trans (Nat.zero_le _)
    exact (ha.reindex (φ := id) (y := x) monotone_id 0 (by
      intro u _ hu
      simp only [id_eq,clip_apply,min_eq_left hu,add_zero])).le_score
  rcases score_spec Q x 0 T with hz|ha
  · exact hz.le.trans (Nat.zero_le _)
  exact (ha.reindex (φ := id) (y := clip x T) monotone_id 0 (by
    intro u _ hu
    simp only [id_eq,clip_apply,min_eq_left hu,add_zero])).le_score

theorem insertion_iff_stopped (τ : Path d → ℝ≥0∞) (k : ℕ) (H M : ℝ) (x : Path d) :
    x ∈ Insertion Q τ k H M ↔
      (clock τ x (32*k),clip x (clock τ x (32*k))) ∈ inserted Q H M := by
  let T := clock τ x (32*k)
  change 4*H ≤ (score Q x 0 T : ℝ) ∧ (∀ t ≤ T, ‖toEuclidean d (x t)‖ ≤ 32*M) ↔
    4*H ≤ (score Q (clip x T) 0 T : ℝ) ∧ (∀ t ≤ T, ‖toEuclidean d (clip x T t)‖ ≤ 32*M)
  rw [score_clip]
  apply and_congr_right
  intro _
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦ by rw [clip_apply,min_eq_left ht]

theorem insertion_iff_part {τ σ : Path d → ℝ≥0∞} {x : Path d} {k : ℕ} (H M : ℝ)
    (ht : (σ x).toNNReal = clock τ x (32*k)) :
    x ∈ Insertion Q τ k H M ↔ stopPart σ x ∈ inserted Q H M := by
  rw [insertion_iff_stopped Q,stopPart,ht]

def admitted (τ : Path d → ℝ≥0∞) (k : ℕ) (H M : ℝ) :=
  {x | epoch τ (32*k) x ≠ ∞} ∩ Insertion Q τ k H M

theorem admitted_decided {τ : Path d → ℝ≥0∞} (ht : Stop τ) (k : ℕ) (H M : ℝ) :
    Decided (epoch τ (32*k)) (admitted Q τ k H M) :=
  epoch_decided ht _ (inserted_meas Q H M)
    (fun _ hx => insertion_iff_part Q H M (epoch_toNNReal hx))

#print axioms admitted_decided

end
end KiwiLean.P5e.KBonus
