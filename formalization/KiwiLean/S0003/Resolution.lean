import KiwiLean.S0003.WindowIntensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Tannery

/-! Continuity of the expected number of sampled chambers under
increasing resolution. Pointwise eventual detection holds for
every individual finite sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def Scans (l : Filter ι) (G : ι → Set (Coord d)) (Q : Set (Coord d)) :=
  (∀ᶠ i in l, G i ⊆ Q) ∧ ∀ C : Set (Coord d), IsOpen C → (Q ∩ C).Nonempty →
    ∀ᶠ i in l, (G i ∩ C).Nonempty

variable {G : ι → Set (Coord d)} {Q : Set (Coord d)}

omit [l.IsCountablyGenerated] [CompactSpace Θ] [SecondCountableTopology Θ]
    [BorelSpace Θ] [TopologicalSpace Θ] [MeasurableSpace Θ] in
lemma Scans.sample (s : Scans l G Q) {n : ℕ} (w : (Fin n → Θ) × (Fin n → ℝ)) :
    Tendsto (fun i => sampleCount F (G i) w) l (𝓝 (sampleCount F Q w)) := by
  unfold sampleCount count
  apply tendsto_finsetSum
  intro t _
  apply tendsto_const_nhds.congr'
  let C := chamber (fun i => F (w.1 i)) w.2 Finset.univ t
  by_cases h : (Q ∩ C).Nonempty
  · filter_upwards [s.2 C (chamber_open _ _ _ _) h] with i hi
    exact (flag_true h).trans (flag_true hi).symm
  filter_upwards [s.1] with i hi
  exact (flag_false h).trans (flag_false (fun p : (G i ∩ C).Nonempty =>
    h (p.mono (inter_subset_inter hi (Subset.refl _))))).symm

variable (c : ∀ x, Continuous (fun t => F t x))
include c

omit [CompactSpace Θ] in
lemma Scans.mean (s : Scans l G Q) {T : ℝ} (p : 0 < T) (n : ℕ) :
    Tendsto (fun i => meanCells ν F (G i) n T) l (𝓝 (meanCells ν F Q n T)) := by
  let inst := offset_prob p
  let prob : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ)^n)
  · exact Eventually.of_forall fun i => (sample_integrable ν F c p (G i) n).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      exact cell_count_bound F (G i) w
  · exact integrable_const _
  exact Eventually.of_forall fun w => s.sample F w

omit [CompactSpace Θ] in
theorem Scans.expected (s : Scans l G Q) {β T : ℝ} (bp : 0 ≤ β) (p : 0 < T) :
    Tendsto (fun i => expectedCells ν F β T (G i)) l (𝓝 (expectedCells ν F β T Q)) := by
  unfold expectedCells blend
  refine tendsto_tsum_of_dominated_convergence (poisson_powers (β*T) 2).summable
    (fun n => (s.mean ν F c p n).const_mul _) ?_
  refine Eventually.of_forall fun i n => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (poisson_nn (by positivity) n)]
  exact mul_le_mul_of_nonneg_left (mean_bound ν F p (G i) n) (poisson_nn (by positivity) n)

end Arrangement
end KiwiLean.S0003
