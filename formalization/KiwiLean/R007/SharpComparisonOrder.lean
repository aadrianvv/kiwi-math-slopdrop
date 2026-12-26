import KiwiLean.R007.ExactCentralPairOrder
import KiwiLean.R007.ExactUniformLatePrice

/-! Independent uniform partitions are comparable with probability of
order n^(-θ). Along even sizes their comparison probability is bounded
above and below by positive multiples of graphicality squared. The two
bounds alone do not identify a limiting comparison coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT BlockFourier
open BlockFourier.MacroBridge BlockFourier.Temperature PartitionSmooth Gaussian
open scoped ENNReal Topology

theorem stationary_pair_floor {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ d e,
      |loc (temperature n) d| ≤ 1 → |loc (temperature n) e| ≤ 1 → c ≤ trueScaledPair θ n d e := by
  obtain ⟨K,cont,pos,lim⟩ := exists_uniform_late_price
  exact central_floor_of_price_limit tp dp stat cont pos lim

theorem graphical_limits_and_comparison_order :
    ∃ θ D G : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ 0 < G ∧ StationaryPrefactor θ D ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      PositiveOrder (fun n : ℕ => (n:ℝ)^θ * (comparableProbability n).toReal) ∧
      PositiveOrder (fun n : ℕ => (comparableProbability (2*n)).toReal /
        ((graphicalProbability (2*n)).toReal)^2) := by
  obtain ⟨θ,D,G,tp,tu,dp,gp,stat,graph,conj⟩ := graphical_and_conjugate_limits
  obtain ⟨c,cp,floor⟩ := stationary_pair_floor tp.le dp stat
  exact ⟨θ,D,G,tp,tu,dp,gp,stat,graph,conj,
    comparison_orders_of_central_floor tp.le dp stat gp graph cp floor⟩

theorem ranked_of_side_cauchy {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) (test : JointSideCauchy θ) :
    ∃ G C : ℝ, 0 < G ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1) := by
  obtain ⟨p,hp,floor⟩ := stationary_pair_floor tp dp stat
  obtain ⟨f,lim,mass⟩ := joint_limit_of_cauchy hp floor test
  exact ranked_of_ae_kernel tp dp stat lim mass

#print axioms stationary_pair_floor
#print axioms graphical_limits_and_comparison_order
#print axioms ranked_of_side_cauchy
end KiwiLean.R007
