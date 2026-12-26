import KiwiLean.S0003.Resolution
import KiwiLean.S0003.FiniteAnchor

/-! The mean chamber count in a window is independent of every
larger offset cutoff. This follows by sampling dense sequences
and using only the finite-dimensional occupancy law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

lemma scans_dense {Q : Set (Coord d)} [Nonempty Q] :
    Scans atTop (fun n => (fun i => (TopologicalSpace.denseSeq Q i).val) ''
      (↑(Finset.range n) : Set ℕ)) Q := by
  constructor
  · exact Eventually.of_forall fun _ _ ⟨i,_,e⟩ =>
      e ▸ (TopologicalSpace.denseSeq Q i).property
  intro C o h
  obtain ⟨x,hx,p⟩ := h
  obtain ⟨i,g⟩ := (TopologicalSpace.denseRange_denseSeq Q).exists_mem_open
    (o.preimage continuous_subtype_val) ⟨⟨x,hx⟩,p⟩
  filter_upwards [eventually_gt_atTop i] with n hn
  exact ⟨_,⟨i,Finset.mem_range.mpr hn,rfl⟩,g⟩

variable (c : ∀ x, Continuous (fun t => F t x))
    {β : ℝ} (bp : 0 ≤ β) {T : ℝ} (p : 0 < T)

include c p bp

omit [CompactSpace Θ] in
lemma expected_mono {Q U : Set (Coord d)} (h : Q ⊆ U) :
    expectedCells ν F β T Q ≤ expectedCells ν F β T U := by
  apply (poisson_bound (show 0 ≤ β*T by positivity) (mean_bound ν F p Q)).tsum_le_tsum _
    (poisson_bound (by positivity) (mean_bound ν F p U))
  intro n
  apply mul_le_mul_of_nonneg_left _ (poisson_nn (by positivity) n)
  apply integral_mono (sample_integrable ν F c p Q n) (sample_integrable ν F c p U n)
  intro w
  unfold sampleCount count
  apply Finset.sum_le_sum
  intro t _
  let C := chamber (fun i => F (w.1 i)) w.2 Finset.univ t
  by_cases a : (Q ∩ C).Nonempty
  · exact (flag_le _).trans (flag_true (a.mono (inter_subset_inter h (Subset.refl _)))).ge
  exact (flag_false a).le.trans (flag_nonneg _)

theorem expected_stable {R : ℝ} (q : 0 < R) {Q : Set (Coord d)}
    (b : ∀ θ, ∀ x ∈ Q, |F θ x| ≤ T) (k : ∀ θ, ∀ x ∈ Q, |F θ x| ≤ R) :
    expectedCells ν F β T Q = expectedCells ν F β R Q := by
  rcases Q.eq_empty_or_nonempty with e|e
  · rw [e]
    have H {U : ℝ} (hu : 0 < U) : expectedCells ν F β U ∅ = 0 := by
      simpa using finite_anchor ν F (∅ : Finset ℕ) (fun _ => 0) c β hu (by simp)
    rw [H p,H q]
  let inst : Nonempty Q := e.to_subtype
  let z : ℕ → Coord d := fun i => (TopologicalSpace.denseSeq Q i).val
  have H := (scans_dense (Q := Q)).expected ν F c bp p
  have J := (scans_dense (Q := Q)).expected ν F c bp q
  refine tendsto_nhds_unique H (J.congr' (Eventually.of_forall fun i => ?_))
  exact (finite_anchor ν F (Finset.range i) z c β q (fun j _ θ =>
    k θ _ (TopologicalSpace.denseSeq Q j).property)).trans
      (finite_anchor ν F (Finset.range i) z c β p (fun j _ θ =>
        b θ _ (TopologicalSpace.denseSeq Q j).property)).symm

end Arrangement
end KiwiLean.S0003
