import KiwiLean.S0003.PatternLaw
import KiwiLean.S0003.ArrangementRepresentatives
import KiwiLean.S0003.WindowIntensity

/-! The finite-dimensional laws give the expected number of cells
hit by a finite test set, regardless of the choice of window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable {ι : Type*} [LinearOrder ι] (u : Finset ι) (z : ι → Coord d)

omit [CompactSpace Θ] [SecondCountableTopology Θ] [BorelSpace Θ] [TopologicalSpace Θ]
    [MeasurableSpace Θ] in
lemma before_projection {T : ℝ} (b : ∀ i ∈ u, ∀ θ, |F θ (z i)| ≤ T) {i : ι} (hi : i ∈ u) :
    ∀ θ, ∀ y ∈ cluster (∅ ∪ before u z i), |F θ (z i+y)| ≤ T := by
  intro θ y hy
  simp only [cluster,Finset.empty_union,Finset.mem_insert,before,Finset.mem_image,
    Finset.mem_filter] at hy
  rcases hy with rfl|⟨j,⟨hj,_⟩,rfl⟩
  · simpa using b i hi θ
  simpa using b j hj θ

variable (c : ∀ x, Continuous (fun t => F t x))
include c

omit [CompactSpace Θ] in
lemma mean_points {T : ℝ} (p : 0 < T) (n : ℕ) :
    meanCells ν F (z '' (↑u : Set ι)) n T =
      ∑ i ∈ u, (sampleLaw ν n T).real (sampleGuard F (z i) ∅ (before u z i) n) := by
  let inst := offset_prob p
  let P : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
  let A (i : ι) := sampleGuard F (z i) ∅ (before u z i) n
  have H (i : ι) : MeasurableSet (A i) := guard_meas F c _ _ _ _
  have E (w : (Fin n → Θ) × (Fin n → ℝ)) :
      sampleCount F (z '' (↑u : Set ι)) w = ∑ i ∈ u, flag (w ∈ A i) :=
    sample_representatives _ _ _ u z
  unfold meanCells
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _ => integrable_flag (H i) _)]
  exact Finset.sum_congr rfl fun i _ => integral_flag (H i) _

theorem finite_anchor (β : ℝ) {T : ℝ} (p : 0 < T)
    (b : ∀ i ∈ u, ∀ θ, |F θ (z i)| ≤ T) :
    expectedCells ν F β T (z '' (↑u : Set ι)) =
      ∑ i ∈ u, pattern ν F β ∅ (before u z i) := by
  unfold expectedCells blend
  simp_rw [mean_points ν F u z c p,Finset.mul_sum]
  exact (hasSum_sum (fun i hi => pattern_law ν F c β p (before_projection F u z b hi))).tsum_eq

end Arrangement
end KiwiLean.S0003
