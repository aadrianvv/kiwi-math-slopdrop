import KiwiLean.S0012.PopulationL1

/-! Gathering all countably many re-rooted limits and smoothing
identities with function parameters opaque, so the kernel need not unfold
the Ulam level enumeration under all of the filter operations. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem gather_all_population_limits (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (Z : ℕ→Tree→ℝ) (W : Tree→ℝ)
    (hpos : ∀ᵐ T ∂gw ν,∀ v : Address,0<W (below T v))
    (hsm : ∀ᵐ T ∂gw ν,W T=(∑ i∈Finset.range (T []),W (below T [i]))/m)
    (hlim : ∀ᵐ T ∂gw ν,Tendsto (fun n=>Z n T) atTop (𝓝 (W T))) :
    ∀ᵐ T ∂gw ν,(∀ v : Address,0<W (below T v) ∧
      W (below T v)=(∑ i∈Finset.range (T v),W (below T (v++[i])))/m) ∧
      ∀ v : Address,Tendsto (fun n=>Z n (below T v)) atTop (𝓝 (W (below T v))) := by
  have hc:=ae_property_all_descendants ν (P:=fun T=>Tendsto (fun n=>Z n T) atTop (𝓝 (W T))) hlim
  have hs:=ae_property_all_descendants ν (P:=fun T=>W T=(∑ i∈Finset.range (T []),W (below T [i]))/m) hsm
  filter_upwards [hpos,hc,hs] with T ht hh hS
  refine ⟨fun v=>⟨ht v,?_⟩,hh⟩
  simpa only [below_below,show (below T v) []=T v from by simp [below]] using hS v

#print axioms gather_all_population_limits
end
end KiwiLean.S0012
