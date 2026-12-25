import KiwiLean.R404.RingCompactSelection
/-! # Countably many compact chart rooms, one sequence of meshes -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology NNReal BoundedContinuousFunction

theorem simultaneous_compact_rooms {X : ℕ → Type*}
    [∀ j, MetricSpace (X j)] [∀ j, CompactSpace (X j)]
    (F : (j : ℕ) → ℕ → X j →ᵇ ℂ) (K : ℕ → ℝ≥0) (B : ℕ → ℝ)
    (bounds : ∀ j i x, ‖F j i x‖ ≤ B j)
    (lip : ∀ j i, LipschitzWith (K j) (F j i)) :
    ∃ G : (j : ℕ) → X j →ᵇ ℂ, ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ j, Tendsto (F j ∘ u) atTop (𝓝 (G j)) := by
  let A (j : ℕ) := range (F j)
  have hc j : IsCompact (closure (A j)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 (B j)) (isCompact_closedBall _ _) (A j) ?_ ?_
    · rintro _ x ⟨i,rfl⟩
      exact mem_closedBall_zero_iff.mpr (bounds j i x)
    · apply UniformEquicontinuous.equicontinuous
      apply LipschitzWith.uniformEquicontinuous _ (K j)
      rintro ⟨_,i,rfl⟩
      exact lip j i
  let bundle (i j : ℕ) := F j i
  have inside (i : ℕ) : bundle i ∈ Set.pi univ (fun j => closure (A j)) :=
    fun j _ => subset_closure (mem_range_self i)
  obtain ⟨G,_,u,mono,t⟩ := (isCompact_univ_pi hc).tendsto_subseq inside
  exact ⟨G,u,mono, fun j => tendsto_pi_nhds.mp t j⟩

#print axioms simultaneous_compact_rooms
end KiwiLean.R404.RingTransfer
