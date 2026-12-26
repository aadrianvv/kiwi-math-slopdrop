import KiwiLean.R007.ExactQuarterFloor
import KiwiLean.R007.ExactTwoAreaOrderLower
import KiwiLean.R007.ExactComparableOrderTransfer
import KiwiLean.R007.ExactJointCauchy

/-! Compact-uniform convergence to any continuous positive late kernel
suffices for sharp upper and lower bounds on the independent comparison
probability, without needing the limiting law of the early record. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT Temperature PartitionSmooth
open scoped ENNReal Topology

theorem central_floor_of_price_limit {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D)
    {K : Arrival → ℝ} (cont : Continuous K) (pos : ∀ q, 0 < K q)
    (limit : ∀ C : Set Arrival, IsCompact C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ X : QuarterInput n, X.obs ∈ C → |X.price - K X.obs| < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ d e,
      |loc (temperature n) d| ≤ 1 → |loc (temperature n) e| ≤ 1 → c ≤ trueScaledPair θ n d e := by
  apply central_pair_floor_of_compact tp dp stat
  intro R rp
  have ne : (arrivalBox R).Nonempty := by
    have B : (tripleBox R).Nonempty := by
      have h := nonempty_Icc.mpr (neg_le_self rp.le)
      exact h.prod (h.prod h)
    have h := nonempty_Icc.mpr (show (-1:ℝ) ≤ 1 by norm_num)
    exact h.prod (h.prod (B.prod B))
  obtain ⟨q,_,least⟩ := (arrival_box_compact R).exists_isMinOn ne cont.continuousOn
  refine ⟨K q/2, half_pos (pos q), ?_⟩
  filter_upwards [limit _ (arrival_box_compact R) _ (half_pos (pos q))] with n hn
  intro X hx
  have le : K q ≤ K X.obs := least hx
  linarith only [le, (abs_lt.mp (hn X hx)).1]

theorem comparison_orders_of_central_floor {θ D G : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) (gp : 0 < G)
    (graph : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal)
      atTop (𝓝 G)) {c : ℝ} (cp : 0 < c)
    (floor : ∀ᶠ n in atTop, ∀ d e, |loc (temperature n) d| ≤ 1 → |loc (temperature n) e| ≤ 1 →
      c ≤ trueScaledPair θ n d e) :
    PositiveOrder (fun n : ℕ => (n:ℝ)^θ * (comparableProbability n).toReal) ∧
    PositiveOrder (fun n : ℕ => (comparableProbability (2*n)).toReal /
      ((graphicalProbability (2*n)).toReal)^2) := by
  obtain ⟨l,lp,low⟩ := actual_paired_numerator_lower θ cp floor
  obtain ⟨u,up,high⟩ := genuine_paired_area_upper_at_stationary tp dp stat
  have pair := pair_raw_to_comparable_order θ ⟨l,lp,u,up,low.and high⟩
  refine ⟨pair,comparable_graphical_ratio_order θ pair ⟨G/2,half_pos gp,G+1,by positivity,?_⟩⟩
  filter_upwards [graph.eventually (lt_mem_nhds (half_lt_self gp)),
    graph.eventually (gt_mem_nhds (lt_add_one _))] with n lo hi
  exact ⟨lo.le,hi.le⟩

#print axioms central_floor_of_price_limit
#print axioms comparison_orders_of_central_floor
end KiwiLean.R007.BlockFourier.MacroBridge
