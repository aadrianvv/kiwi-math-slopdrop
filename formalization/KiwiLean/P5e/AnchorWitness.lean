import KiwiLean.P5e.AnchorBasic
import KiwiLean.P5e.HorizonWitness

/-! Drop the endpoint requirement when passing to the horizon bound. -/
namespace KiwiLean.P5e.Bonus
open Restart
open scoped NNReal
noncomputable section

theorem Anchored.toRewardWitness {x : Path} {s t : ℝ≥0} {n : ℕ} (h : Anchored x s t n) :
    RewardWitness x (t:ℝ) n := by
  obtain ⟨u,_,rfl,hu⟩ := h
  exact ⟨u,fun i hi ↦ hu.mono hi le_rfl,hu⟩

theorem score_witness (x : Path) (T : ℝ≥0) : RewardWitness x (T:ℝ) (score x 0 T) := by
  rcases score_spec x 0 T with he|ha
  · rw [he]
    exact ⟨fun _ ↦ 0,fun _ _ ↦ T.property,by simp,by simp⟩
  exact ha.toRewardWitness

#print axioms score_witness
end
end KiwiLean.P5e.Bonus