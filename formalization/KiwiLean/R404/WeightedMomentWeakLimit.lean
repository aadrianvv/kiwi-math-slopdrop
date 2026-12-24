import KiwiLean.R404.WeightedMomentTightness
import KiwiLean.R404.WeightedMomentWeakContinuity
import Mathlib.Topology.Ultrafilter

/-! Compactness and moment determinacy give weak convergence of the
volume-weighted finite measures, including arbitrary countably or
non-countably generated parameter filters. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Classical Real BigOperators Topology

namespace KiwiLean.R404

theorem weak_tendsto_of_common_factorial_moments {ι σ : Type*} [Nonempty σ]
    (l : Filter ι) [l.NeBot] (μ : σ → ι → FiniteMeasure ℝ) {C : ℝ} (hC : 0 < C)
    (hFact : ∀ j, ∀ᶠ i in l, FactorialMomentBudget (μ j i : Measure ℝ) C)
    (hMom : ∀ n : ℕ, ∃ a : ℝ, ∀ j,
      Tendsto (fun i => ∫ x, x^n ∂(μ j i : Measure ℝ)) l (𝓝 a)) :
    ∃ ν : FiniteMeasure ℝ, FactorialMomentBudget (ν:Measure ℝ) C ∧
      ∀ j, Tendsto (μ j) l (𝓝 ν) := by
  let j₀ : σ := Classical.choice inferInstance
  have hK := isCompact_momentCompactSet C
  have hMem (j : σ) : ∀ᶠ i in l, μ j i ∈ momentCompactSet C :=
    (hFact j).mono (fun _ hi => hi.mem_momentCompactSet hC.le)
  obtain ⟨ν,hν,hCluster⟩ := hK.exists_mapClusterPt_of_frequently (hMem j₀).frequently
  let a (n : ℕ) := (hMom n).choose
  have hMom' (n : ℕ) (j : σ) : Tendsto (fun i => ∫ x, x^n ∂(μ j i : Measure ℝ)) l (𝓝 (a n)) :=
    (hMom n).choose_spec j
  have hIdentify {j : σ} {ν' : FiniteMeasure ℝ} (hc : MapClusterPt ν' l (μ j)) :
      FactorialMomentBudget (ν':Measure ℝ) C ∧ ∀ n, (∫ x, x^n ∂(ν':Measure ℝ)) = a n := by
    obtain ⟨U,hUl,hU⟩ := mapClusterPt_iff_ultrafilter.mp hc
    have H := (hFact j).filter_mono hUl
    refine ⟨weak_limit_factorialMomentBudget hC.le hU H,?_⟩
    intro n
    exact tendsto_nhds_unique (weak_limit_pow_tendsto hC.le hU H n) ((hMom' n j).mono_left hUl)
  have hN := hIdentify hCluster
  refine ⟨ν,hN.1,fun j => hK.tendsto_nhds_of_unique_mapClusterPt (hMem j) (fun ν' _ hCluster' => ?_)⟩
  have hN' := hIdentify hCluster'
  apply FiniteMeasure.toMeasure_injective
  exact measure_eq_of_factorial_moments (ν':Measure ℝ) (ν:Measure ℝ) hC hN'.1 hN.1
    (fun n => (hN'.2 n).trans (hN.2 n).symm)

#print axioms weak_tendsto_of_common_factorial_moments
end KiwiLean.R404

