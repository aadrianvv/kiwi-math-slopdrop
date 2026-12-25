import KiwiLean.R007.OrdinaryModalSharp
import KiwiLean.R007.UniformPartitionPowers
import KiwiLean.R007.Exponents

/-! Sharp asymptotics for one uniform integer partition. The two
probabilities have the same strictly positive amplitude. The exponent is
identified by the persistence rate of the original stationary cusp
process, for every continuous version. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Set MeasureTheory ProbabilityTheory Filter Real Gaussian Asymptotics
open scoped ENNReal NNReal Topology

theorem graphical_and_conjugate_limits :
    ∃ θ D C : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ 0 < C ∧ StationaryPrefactor θ D ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 C) := by
  obtain ⟨θ,D,tp,tu,dp,pref,_⟩ := canonical_ordinary_gibbs_order
  obtain ⟨c,_,_,cp,conj,graph⟩ := BlockFourier.Temperature.stationary_single_partition_constants dp pref
  exact ⟨θ,D,_,tp,tu,dp,cp,pref,graph,conj⟩

theorem graphical_and_conjugate_equivalents :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : ℝ → Ω → ℝ, CuspProcess P G) ∧
    ∃ θ D C : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ 0 < C ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : ℝ → Ω → ℝ},
        CuspProcess P G → θ = persistenceRate P G ∧
          Tendsto (fun t => exp (θ*t)*survival P G t) atTop (𝓝 D)) ∧
      ((fun n : ℕ => (graphicalProbability n).toReal) ~[atTop ⊓ 𝓟 {n : ℕ | Even n}]
        (fun n : ℕ => C * (n:ℝ)^(-(θ/2)))) ∧
      ((fun n : ℕ => (conjugateProbability n).toReal) ~[atTop]
        (fun n : ℕ => C * (n:ℝ)^(-(θ/2)))) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal /
        (conjugateProbability (2*n)).toReal) atTop (𝓝 1) := by
  obtain ⟨θ,D,C,tp,tu,dp,cp,pref,graph,conj⟩ := graphical_and_conjugate_limits
  refine ⟨cusp_exists,θ,D,C,tp,tu,dp,cp,?_,graphical_power_even cp graph,
    uniform_partition_power_equivalent le_rfl cp conj,Switch.graphical_among_conjugate⟩
  intro Ω _ P G process
  obtain ⟨lim,_,rate⟩ := process.persistence dp pref
  exact ⟨(rate.csInf_eq ((Set.nonempty_Ioi : (Ioi (0:ℝ)).Nonempty).image _)).symm,lim⟩

#print axioms graphical_and_conjugate_limits
#print axioms graphical_and_conjugate_equivalents
end KiwiLean.R007
