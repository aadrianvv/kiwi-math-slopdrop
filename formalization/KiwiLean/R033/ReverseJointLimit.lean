import KiwiLean.R033.ReverseHistoryVanish

/-! Every joint weak limit decodes every physical suffix by the same
Borel map. All cuts use one subsequence and one limiting row law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology

theorem reverse_suffix_push {μ : ProbabilityMeasure ReverseHistory}
    (small : ∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) (j : ℕ) :
    MeasurePreserving (reverseSum ∘ suffixAt j) ((μ : Measure ReverseHistory).map reverseRows)
      ((μ.map (reverseAt j)) : Measure C(ℝ,ℝ)) := by
  refine ⟨reverseSum_suffix_measurable j,?_⟩
  rw [Measure.map_map (reverseSum_suffix_measurable j) reverseRows_continuous.measurable]
  change Measure.map _ (μ : Measure ReverseHistory) = Measure.map (reverseAt j) _
  exact Measure.map_congr (small.mono fun _ hz => reverseSum_suffix hz j)

theorem reverse_joint_tail_limit {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {μ : ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) (weak : Tendsto P atTop (𝓝 μ))
    (j : ℕ) :
    ReverseTailLimit F ((μ : Measure ReverseHistory).map reverseRows)
      j (reverseClock s j) f reverseSum (fun y t => y t) := by
  have small := reverse_history_small_ae obs weak
  exact ⟨μ.map (reverseAt j),_,reverse_suffix_push small j,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak (reverseAt_continuous j),obs j⟩

theorem reverse_joint_cluster {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {f : ℝ → ℝ} (obs : ExpandingReverseWindows F P s f) :
    ∃ (μ : ProbabilityMeasure ReverseHistory) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (P ∘ k) atTop (𝓝 μ) ∧
      (∀ᵐ z ∂(μ : Measure ReverseHistory), Tendsto z atTop (𝓝 0)) ∧
      ∀ j, ReverseTailLimit F ((μ : Measure ReverseHistory).map reverseRows)
        j (reverseClock s j) f reverseSum (fun y t => y t) := by
  obtain ⟨μ,k,mono,weak⟩ := reverse_history_cluster obs
  exact ⟨μ,k,mono,weak,reverse_history_small_ae (obs.comp mono) weak,
    reverse_joint_tail_limit (obs.comp mono) weak⟩

#print axioms reverse_joint_cluster
end KiwiLean.R033
