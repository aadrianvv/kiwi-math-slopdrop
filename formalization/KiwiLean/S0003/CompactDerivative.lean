import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Compact parameter domains simplify differentiation under the
integral. A jointly continuous derivative has a local uniform bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Newton

lemma compact_deriv {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [CompactSpace S] [OpensMeasurableSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    {F G : ℝ → S → ℝ} (C : Continuous (Function.uncurry F))
    (D : Continuous (Function.uncurry G))
    (H : ∀ t y, HasDerivAt (fun s => F s y) (G t y) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, F s y ∂μ) (∫ y, G t y ∂μ) t := by
  let T := Icc (t-1) (t+1)
  have m : T ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have K : IsCompact (T ×ˢ (univ : Set S)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨B,hB⟩ := K.exists_bound_of_continuousOn D.continuousOn
  have P (u : ℝ) : Continuous (F u) := C.comp (continuous_const.prodMk continuous_id')
  have Q : Continuous (G t) := D.comp (continuous_const.prodMk continuous_id')
  have I : Integrable (F t) μ :=
    integrableOn_univ.mp ((P t).continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => B) m
    (Eventually.of_forall fun s => (P s).aestronglyMeasurable)
    I Q.aestronglyMeasurable (Eventually.of_forall fun y s hs => hB (s,y) ⟨hs,mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun y s _ => H s y)).2

end Newton
end KiwiLean.S0003
