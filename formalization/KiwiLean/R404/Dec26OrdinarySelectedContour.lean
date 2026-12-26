import KiwiLean.R404.Dec26OrdinaryCompactifiedWalls
import KiwiLean.R404.Dec26OrdinaryContourCost

/-! A selected circuit that is no more expensive than a vanishing-error
candidate approaches the physical wall. Two independent front doors:
the cost may be Hausdorff on traces, or an infimum over paired
parametrizations. Neither assumes equality of minimizers. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryWall
open Set Metric Filter Topology KiwiLean.R404.OrdinaryLoopMetric
open scoped ENNReal Topology
variable {T X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem selected_trace_of_bound {e : X → Y} (he : Topology.IsInducing e) {K : Set X} (kc : IsCompact K)
    (F : ℕ → Set X) (cost : ℕ → ℝ≥0∞)
    (minimizes : ∀ᶠ n in atTop, hausdorffEDist (e '' F n) (e '' K) ≤ cost n)
    (competitor : Tendsto cost atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b ∈ F n, ∃ k ∈ K, dist b k < ε := by
  apply directed_from_compactification he kc F
  intro δ dp
  have good := competitor.eventually_lt_const (ENNReal.ofReal_pos.mpr dp)
  filter_upwards [minimizes,good] with n cheap small b hb
  obtain ⟨_,⟨k,hk,rfl⟩,close⟩ := infEDist_lt_iff.mp
    ((infEDist_le_hausdorffEDist_of_mem (t := e '' K) (mem_image_of_mem e hb)).trans_lt (cheap.trans_lt small))
  rw [edist_dist] at close
  exact ⟨k,hk,lt_of_not_ge (fun no => (ENNReal.ofReal_le_ofReal no).not_gt close)⟩

theorem selected_parameter_of_bound {e : X → Y} (he : Topology.IsInducing e) {K : Set X} (kc : IsCompact K)
    (F : ℕ → Set X) (A : ℕ → Curve T Y) (B : Curve T Y)
    (a : ∀ n f, f ∈ A n → Set.range f = e '' F n) (b : ∀ g ∈ B, Set.range g = e '' K)
    (cost : ℕ → ℝ≥0∞) (minimizes : ∀ᶠ n in atTop, curveCost (A n) B ≤ cost n)
    (competitor : Tendsto cost atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ F n, ∃ k ∈ K, dist z k < ε := by
  apply selected_trace_of_bound he kc F cost _ competitor
  filter_upwards [minimizes] with n h
  exact (trace_cost_le (A n) B _ _ (a n) b).trans h

#print axioms selected_parameter_of_bound
end KiwiLean.R404.OrdinaryWall
end

