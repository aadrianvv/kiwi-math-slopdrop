import KiwiLean.R007.ExactWeightedTight
import KiwiLean.R007.TieEquivalent

/-! Sharp asymptotics for a uniform partition and two independent
uniform partitions. The persistence exponent is shared by all
continuous realizations of the centered stationary cusp process. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Set ProbabilityTheory MeasureTheory Filter Real Gaussian Asymptotics PartitionSmooth
open scoped ENNReal NNReal Topology

theorem ordered_from_comparable {θ C : ℝ}
    (conv : Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (n:ℝ)^θ*(orderedProbability n).toReal) atTop (𝓝 (C/2)) := by
  have H := (conv.add (superpolynomial_ties θ)).div_const 2
  rw [add_zero] at H
  apply H.congr
  intro n
  rw [true_compare_linear]
  ring

theorem ranked_at_stationary {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D) :
    ∃ G C : ℝ, 0 < G ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1) := by
  obtain ⟨C,u,K,hu,hk,b⟩ := BlockFourier.MacroBridge.weighted_quarter_control tp dp stat
  exact BlockFourier.MacroBridge.ranked_of_low_orthants tp dp stat hu hk b
    (stationary_raw_orthants dp stat)

theorem partition_equivalents :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : ℝ → Ω → ℝ, CuspProcess P G) ∧
    ∃ θ D G C : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 < D ∧ 0 < G ∧ 0 < C ∧
      (∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ},
        CuspProcess P Y → θ = persistenceRate P Y ∧
          Tendsto (fun t => exp (θ*t)*survival P Y t) atTop (𝓝 D)) ∧
      ((fun n : ℕ => (graphicalProbability n).toReal) ~[atTop ⊓ 𝓟 {n : ℕ | Even n}]
        (fun n : ℕ => G * (n:ℝ)^(-(θ/2)))) ∧
      ((fun n : ℕ => (conjugateProbability n).toReal) ~[atTop]
        (fun n : ℕ => G * (n:ℝ)^(-(θ/2)))) ∧
      ((fun n : ℕ => (comparableProbability n).toReal) ~[atTop]
        (fun n : ℕ => C * (n:ℝ)^(-θ))) ∧
      ((fun n : ℕ => (orderedProbability n).toReal) ~[atTop]
        (fun n : ℕ => (C/2) * (n:ℝ)^(-θ))) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal /
        ((graphicalProbability (2*n)).toReal)^2) atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal /
        (conjugateProbability (2*n)).toReal) atTop (𝓝 1) := by
  obtain ⟨θ,D,tp,tu,dp,pref,_⟩ := canonical_ordinary_gibbs_order
  obtain ⟨G,C,gp,cp,graph,conj,comp,ratio,frac⟩ := ranked_at_stationary tp.le dp pref
  refine ⟨cusp_exists,θ,D,G,C,tp,tu,dp,gp,cp,?_,graphical_power_even gp graph,
    uniform_partition_power_equivalent le_rfl gp conj,
    uniform_partition_power_equivalent le_rfl cp comp,
    uniform_partition_power_equivalent le_rfl (half_pos cp) (ordered_from_comparable comp),
    ratio,frac⟩
  intro Ω _ P Y process
  obtain ⟨lim,_,rate⟩ := process.persistence dp pref
  exact ⟨(rate.csInf_eq ((Set.nonempty_Ioi : (Ioi (0:ℝ)).Nonempty).image _)).symm,lim⟩

#print axioms partition_equivalents
end KiwiLean.R007
