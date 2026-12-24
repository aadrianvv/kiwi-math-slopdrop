import Mathlib

/-! Cramér-Wold in the real finite-dimensional normed spaces used here.
The sample vectors carry the sup norm, so choose a continuous linear
equivalence to a Euclidean space only for applying Lévy's theorem. -/
namespace KiwiLean.P5d
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
noncomputable section

variable {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {X : ℕ → Ω → E} {Y : Ω' → E}

theorem distribution_of_linear_char
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (h : ∀ L : E →L[ℝ] ℝ,
      Tendsto (fun n ↦ charFun (μ.map (fun ω ↦ L (X n ω))) (1:ℝ)) atTop
        (𝓝 (charFun (ν.map (fun ω ↦ L (Y ω))) (1:ℝ)))) :
    TendstoInDistribution X atTop Y (fun _ ↦ μ) ν := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq
    (by unfold F; rw [finrank_euclideanSpace_fin])
  have hx (n : ℕ) := (e.continuous.measurable.comp (hX n)).aemeasurable (μ := μ)
  have hy := (e.continuous.measurable.comp hY).aemeasurable (μ := ν)
  have hh : TendstoInDistribution (fun n ↦ e ∘ X n) atTop (e ∘ Y) (fun _ ↦ μ) ν := by
    refine TendstoInDistribution.of_tendsto_charFun hx hy ?_
    intro t
    let L : E →L[ℝ] ℝ := (innerSL ℝ t).comp e.toContinuousLinearMap
    have he (z : E) : ⟪e z,t⟫ = L z := by rw [real_inner_comm]; rfl
    have he₁ (n : ℕ) : charFun (μ.map (e ∘ X n)) t =
        charFun (μ.map (fun ω ↦ L (X n ω))) (1:ℝ) := by
      rw [charFun_map_eq_charFun_map_inner_one (hx n)]
      simp only [Function.comp_apply,he]
    have he₂ : charFun (ν.map (e ∘ Y)) t =
        charFun (ν.map (fun ω ↦ L (Y ω))) (1:ℝ) := by
      rw [charFun_map_eq_charFun_map_inner_one hy]
      simp only [Function.comp_apply,he]
    simp_rw [he₁,he₂]
    exact h L
  have hc := hh.continuous_comp e.symm.continuous
  simpa only [Function.comp_def,e.symm_apply_apply] using hc

#print axioms distribution_of_linear_char
end
end KiwiLean.P5d
