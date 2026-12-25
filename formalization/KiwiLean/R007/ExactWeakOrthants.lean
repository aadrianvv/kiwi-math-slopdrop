import KiwiLean.R007.ExactOrthantPort
import KiwiLean.R007.ExactQuarterLayerLimit
import KiwiLean.R007.ExactRankedQuarterLimit
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Compact containment plus convergence of ordinary orthant masses
determines the weak limit, including the case of atoms on faces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set SideCLT
open scoped ENNReal NNReal Topology

theorem weak_of_low_orthants {μ : ℕ → FiniteMeasure LowTriple}
    {C : Set (FiniteMeasure LowTriple)} (comp : IsCompact C) (inside : ∀ᶠ n in atTop, μ n ∈ C)
    (prices : ∀ r s d : ℝ, ∃ l : ℝ, Tendsto (fun n => (μ n).toMeasure.real
      (lowOrthant r s d)) atTop (𝓝 l)) :
    ∃ ν, Tendsto μ atTop (𝓝 ν) := by
  obtain ⟨ν,_,cl⟩ := comp.exists_mapClusterPt_of_frequently inside.frequently
  refine ⟨ν,comp.tendsto_nhds_of_unique_mapClusterPt inside ?_⟩
  intro ξ _ cx
  let A := fun u => comap μ (𝓝 u) ⊓ (atTop : Filter ℕ)
  have non (u) (h : MapClusterPt u atTop μ) : (A u).NeBot := by
    apply inf_neBot_iff_frequently_left.mpr
    intro S hS
    obtain ⟨V,hV,sub⟩ := hS
    exact (mapClusterPt_iff_frequently.mp h V hV).mono fun _ hv => sub hv
  have := non ν cl
  have := non ξ cx
  have L (u) : Tendsto μ (A u) (𝓝 u) := tendsto_comap.mono_left inf_le_left
  apply FiniteMeasure.toMeasure_injective
  apply low_orthant_ext
  intro r s d
  exact le_antisymm (orthant_bound inf_le_right inf_le_right (L ξ) (L ν) prices r s d)
    (orthant_bound inf_le_right inf_le_right (L ν) (L ξ) prices r s d)

theorem ranked_of_low_orthants {θ D : ℝ} (tp : 0 ≤ θ) (dp : 0 < D)
    (stat : StationaryPrefactor θ D)
    {C : ℝ≥0} {u : ℕ → ℝ≥0} {K : ℕ → Set LowTriple}
    (hu : Tendsto u atTop (𝓝 0)) (hk : ∀ i, IsCompact (K i))
    (bounds : ∀ᶠ n in atTop, (weightedQuarterLaw θ n).mass ≤ C ∧
      ∀ i, weightedQuarterLaw θ n (K i)ᶜ ≤ u i)
    (conv : ∀ r s d : ℝ, ∃ l : ℝ, Tendsto (fun n => rawOrthant θ n r s d) atTop (𝓝 l)) :
    ∃ G C : ℝ, 0 < G ∧ 0 < C ∧
      Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n : ℕ => (comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n : ℕ => (graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1) := by
  have compact := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hk
    (.inl inferInstance)
  obtain ⟨ν,weak⟩ := weak_of_low_orthants compact bounds (weighted_orthant_convergence conv)
  exact ranked_of_quarter_limit tp dp stat weak

#print axioms weak_of_low_orthants
#print axioms ranked_of_low_orthants
end KiwiLean.R007.BlockFourier.MacroBridge
