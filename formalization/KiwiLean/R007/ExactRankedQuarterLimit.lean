import KiwiLean.R007.ExactWeightedLocalKernel
import KiwiLean.R007.ExactWeightedNonzero
import KiwiLean.R007.SharpComparisonOrder

/-! A weak limit of one finite three-dimensional measure suffices for
all the constants. Its mass and its regularity need no separate inputs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT BlockFourier
open BlockFourier.MacroBridge BlockFourier.Temperature PartitionSmooth Gaussian
open scoped ENNReal Topology

theorem ranked_of_quarter_limit {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) {ν : FiniteMeasure LowTriple}
    (conv : Tendsto (weightedQuarterLaw θ) atTop (𝓝 ν)) :
    ∃ G C : ℝ, 0 < G ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1) := by
  obtain ⟨f,_,lim⟩ := joint_kernel_from_weighted
    (θ := θ) ⟨ν,weighted_limit_nonzero tp dp stat conv,conv⟩
  apply ranked_of_side_cauchy tp dp stat
  exact ae_of_all _ fun z => (lim z.1 z.2).cauchySeq

#print axioms ranked_of_quarter_limit
end KiwiLean.R007
