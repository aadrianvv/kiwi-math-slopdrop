import KiwiLean.P4a.PerronKernel
import KiwiLean.P4a.KernelMinor
import KiwiLean.P4a.KernelTranspose

/-! A killed Markov window with positive square-integrable pair densities
has the full hypotheses for the exponential projection theorem. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {μ : Measure S} {K : ℝ → S × S → ℝ} {D : Set S}
    {Z : ℝ → Ω → S} {Y : ℝ → Ω → ℝ} {g : S → ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [Add S] [MeasurableAdd₂ S]

theorem KilledKernel.perron (h : KilledKernel Z g P (μ.restrict D) K)
    (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (he : ∀ s, Y s =ᵐ[P] g ∘ Z s) (hc : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hD : MeasurableSet D) (hu : μ.restrict D ≠ 0) :
    Perron.Flow (fun t ↦ kernelOp (μ.restrict D) (K t)) := by
  obtain ⟨hb,hc'⟩ := hm.flow hs hZ hl hg he hc hD h.action h.law
  have hk := h.mem 1 zero_lt_one
  have hp := h.pos 1 zero_lt_one
  refine ⟨hc',hb,fun t ht ↦ kernel_improving (h.mem t ht) (h.pos t ht),
    kernelOp_compact hk,?_,?_⟩
  · obtain ⟨U,hU,hU',had⟩ := kernelOp_dual hk hp
    exact ⟨U,hU,fun x hx hn ↦ hU' x ((Lp.coeFn_nonneg _).mpr hx) hn,had⟩
  obtain ⟨f,hf,hn,c,hc₀,hle⟩ := kernelOp_minorant hk hp hu
  refine ⟨f,(Lp.coeFn_nonneg _).mp hf,hn,c,hc₀,(Lp.coeFn_le _ _).mp ?_⟩
  filter_upwards [hle,Lp.coeFn_smul c f] with x hx h'
  rw [h',Pi.smul_apply,smul_eq_mul]
  exact hx

theorem MarkovState.perron (hm : MarkovState Z P) (hs : StationaryState Z P)
    (hZ : ∀ t, Measurable (Z t)) (hl : ∀ s, HasLaw (Z s) μ P) (hg : Measurable g)
    (he : ∀ s, Y s =ᵐ[P] g ∘ Z s) (hc : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hD : MeasurableSet D) (hu : μ.restrict D ≠ 0)
    (hdensity : ∀ t > 0, EquivalentL2 ((μ.restrict D).prod (μ.restrict D))
      ((P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)))) :
    ∃ (T : ℝ → Perron.Op (μ.restrict D)) (K : ℝ → S × S → ℝ),
      Perron.Flow T ∧ (∀ t > 0, KernelAction (μ.restrict D) (K t) (T t)) ∧
      (∀ t > 0, MemLp (K t) 2 ((μ.restrict D).prod (μ.restrict D))) ∧
      ∀ t > 0, (P.restrict (window Z g (grid t) 0)).map (fun ω ↦ (Z 0 ω,Z t ω)) =
        ((μ.restrict D).prod (μ.restrict D)).withDensity (fun p ↦ ENNReal.ofReal (K t p)) := by
  obtain ⟨K,hK⟩ := killed_kernel_of_density
    (ν := μ.restrict D) (Z := Z) (g := g) (P := P) hdensity
  exact ⟨_,K,hK.perron hm hs hZ hl hg he hc hD hu,hK.action,hK.mem,hK.law⟩

#print axioms KilledKernel.perron
#print axioms MarkovState.perron
end
end KiwiLean.P4a
