import KiwiLean.P5e.RestartDelay
import KiwiLean.P5e.RestartFresh

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000


variable {τ : Path → ℝ≥0∞} {x : Path} {n : ℕ}

/-- The sum of the first n stopping durations, retaining infinity
instead of converting a failed trial into a zero-length segment. -/
def epoch (τ : Path → ℝ≥0∞) : ℕ → Path → ℝ≥0∞
  | 0 => fun _ => 0
  | n+1 => after τ (epoch τ n)

theorem Stop.epoch (ht : Stop τ) (n : ℕ) : Stop (Restart.epoch τ n) := by
  induction n with
  | zero => exact const_stop (0:ℝ≥0)
  | succ n ih => exact ht.after ih

theorem epoch_toNNReal (hf : epoch τ n x ≠ ∞) :
    (epoch τ n x).toNNReal = clock τ x n := by
  induction n generalizing x with
  | zero => simp [epoch]
  | succ n ih =>
    rw [epoch] at hf ⊢
    obtain ⟨h₁,h₂⟩ := after_finite.mp hf
    rw [after,ENNReal.toNNReal_add h₁ h₂,ih h₂,add_comm (τ x).toNNReal]
    exact (Finset.sum_range_succ' (fun i => (parts τ i x).1) n).symm

theorem epoch_eq_clock (hf : epoch τ n x ≠ ∞) :
    epoch τ n x = (clock τ x n : ℝ≥0∞) := by
  rw [← epoch_toNNReal hf,ENNReal.coe_toNNReal hf]

theorem fresh_epoch (hx : x 0 = 0) (hf : epoch τ n x ≠ ∞) :
    fresh (epoch τ n) x = (fresh τ)^[n] x := by
  rw [fresh,epoch_toNNReal hf,iterate_fresh τ x hx]

theorem Stop.decided_finite (ht : Stop τ) : Decided τ {x | τ x ≠ ∞} := by
  refine ⟨(measurableSet_eq_fun ht.meas measurable_const).compl,
    fun x hx => ⟨hx,fun y he => ?_⟩⟩
  change τ y ≠ ∞
  rw [ht.equal_of_agree hx he]
  exact hx

/-- A success depending on the duration and clipped path is known
at the corresponding extended epoch, before drawing the exit path. -/
theorem epoch_decided (ht : Stop τ) (n : ℕ) {S : Set Stopped} (hs : MeasurableSet S)
    {A : Set Path} (ha : ∀ x, epoch τ n x ≠ ∞ →
      (x ∈ A ↔ stopPart (epoch τ n) x ∈ S)) :
    Decided (epoch τ n) ({x | epoch τ n x ≠ ∞} ∩ A) := by
  have he : {x | epoch τ n x ≠ ∞} ∩ A =
      {x | epoch τ n x ≠ ∞} ∩ stopPart (epoch τ n) ⁻¹' S := by
    ext x
    exact and_congr_right (ha x)
  rw [he]
  exact (ht.epoch n).decided_finite.test (legal_part (ht.epoch n)) hs

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem epoch_finite (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) :
    ∀ᵐ x ∂Law B, epoch τ n x ≠ ∞ := by
  induction n with
  | zero => simp [epoch]
  | succ n ih =>
    have hh := (fresh_preserves hB ht hf).quasiMeasurePreserving.ae ih
    filter_upwards [hf,hh] with x hx h'
    change after τ (epoch τ n) x ≠ ∞
    exact after_finite.mpr ⟨hx,h'⟩

theorem epoch_measure (hB : BrownianMesh X μ B) (ht : Stop τ)
    (hf : ∀ᵐ x ∂Law B, τ x ≠ ∞) (n : ℕ) (A : Set Path) :
    Law B ({x | epoch τ n x ≠ ∞} ∩ A) = Law B A := by
  apply measure_congr
  filter_upwards [epoch_finite hB ht hf n] with x hx
  exact propext ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩

#print axioms epoch_decided
#print axioms epoch_finite


end
end KiwiLean.P5e.Restart
