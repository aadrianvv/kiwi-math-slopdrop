module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrthantReplay
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Filter Set
open scoped BigOperators Topology

theorem exp_root_slope (a : ℝ) :
    Tendsto (fun t : ℝ => (1-Real.exp (t*a))/t) (𝓝[≠] 0) (𝓝 (-a)) := by
  have H : HasDerivAt (fun t : ℝ => 1-Real.exp (t*a)) (-a) 0 := by
    have H₀ := ((hasDerivAt_id (0:ℝ)).mul_const a).exp
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub H₀ using 1 <;> simp [Pi.sub_def]
  have h := hasDerivAt_iff_tendsto_slope.mp H
  simpa [slope_fun_def_field] using h

theorem exponential_orthant_limit {I : Type*} [Fintype I] (a : I → ℝ)
    (ha : ∀ i, a i ≠ 0) (b : ℝ) :
    Tendsto (fun t : ℝ => t^(Fintype.card I) * Real.exp (t*b) / (∏ i, (1-Real.exp (t*a i))))
      (𝓝[≠] 0) (𝓝 ((∏ i, (-a i))⁻¹)) := by
  have hD : Tendsto (fun t : ℝ => ∏ i, (1-Real.exp (t*a i))/t)
      (𝓝[≠] 0) (𝓝 (∏ i, -a i)) :=
    tendsto_finsetProd Finset.univ fun i _ => exp_root_slope (a i)
  have he : Tendsto (fun t : ℝ => Real.exp (t*b)) (𝓝[≠] 0) (𝓝 1) := by
    have H : ContinuousAt (fun t : ℝ => Real.exp (t*b)) 0 := by fun_prop
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  have hN : (∏ i, -a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (ha i))
  have H := he.div hD hN
  change Tendsto (fun t : ℝ => Real.exp (t*b) / (∏ i, (1-Real.exp (t*a i))/t))
    (𝓝[≠] 0) (𝓝 (1/(∏ i, -a i))) at H
  rw [one_div] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [Finset.prod_div_distrib,Finset.prod_const, Finset.card_univ,div_div_eq_mul_div]
  ring

#print axioms exponential_orthant_limit
end KiwiLean.Speyer.Structure
