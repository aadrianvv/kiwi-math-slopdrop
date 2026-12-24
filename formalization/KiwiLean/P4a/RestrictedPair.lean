import KiwiLean.P4a.KernelPair

/-! The density representation itself forces the endpoint supports;
there is no need to recheck the boundary event when proving contraction. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

variable {S Ω : Type} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure S} [IsFiniteMeasure μ] {P : Measure Ω}
    {X Y : Ω → S} {A : Set Ω} {D : Set S} {K : S × S → ℝ}
    {T : Lp ℝ 2 (μ.restrict D) →L[ℝ] Lp ℝ 2 (μ.restrict D)}

omit [IsFiniteMeasure μ] in
theorem restricted_marginal (hD : MeasurableSet D)
    (hX : Measurable X) (hlX : HasLaw X μ P)
    (h : ∀ᵐ ω ∂P.restrict A, X ω ∈ D) :
    (P.restrict A).map X ≤ μ.restrict D := by
  have he : A ≤ᵐ[P] X ⁻¹' D := (ae_restrict_iff (hX hD)).mp h
  rw [← hlX.map_eq,Measure.restrict_map hX hD]
  exact Measure.map_mono (Measure.restrict_mono' he le_rfl) hX

theorem KernelAction.restricted_contraction (h : KernelAction (μ.restrict D) K T)
    (hD : MeasurableSet D) (hX : Measurable X) (hY : Measurable Y)
    (hlX : HasLaw X μ P) (hlY : HasLaw Y μ P)
    (hp : (P.restrict A).map (fun ω ↦ (X ω,Y ω)) =
      ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K p))) :
    ‖T‖ ≤ 1 := by
  have hc : (P.restrict A).map (fun ω ↦ (X ω,Y ω)) ≪ (μ.restrict D).prod (μ.restrict D) :=
    hp.symm ▸ withDensity_absolutelyContinuous _ _
  refine h.contraction hX hY (restricted_marginal hD hX hlX ?_)
    (restricted_marginal hD hY hlY ?_) hp
  · exact ae_of_ae_map (hX.prodMk hY).aemeasurable (p := fun p ↦ p.1 ∈ D)
      (hc.ae_le (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hD)))
  exact ae_of_ae_map (hX.prodMk hY).aemeasurable (p := fun p ↦ p.2 ∈ D)
    (hc.ae_le (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hD)))

#print axioms KernelAction.restricted_contraction
end
end KiwiLean.P4a
