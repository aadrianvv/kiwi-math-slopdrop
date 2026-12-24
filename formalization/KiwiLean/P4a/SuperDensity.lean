import KiwiLean.P4a.PairDensity

/-! A strictly positive likelihood integrable to some power larger than two.
The exponent may depend on the transition time and process parameters.
Different exponents in two independent branches cause no loss of strictness. -/
namespace KiwiLean.P4a
open Set MeasureTheory Measure Filter Real
open scoped ENNReal Topology
noncomputable section

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {ρ σ : Measure β}

def SuperDensity (μ ν : Measure α) : Prop :=
  ∃ p : ℝ, 2 < p ∧ ∃ g : α → ℝ, Measurable g ∧ MemLp g (ENNReal.ofReal p) μ ∧
    (∀ᵐ x ∂μ, 0 < g x) ∧ ν = μ.withDensity (fun x ↦ ENNReal.ofReal (g x))

theorem SuperDensity.toL2 [IsFiniteMeasure μ] (h : SuperDensity μ ν) : EquivalentL2 μ ν := by
  obtain ⟨p,hp,g,hg,hi,hu,he⟩ := h
  exact ⟨g,hg,hi.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp.le),hu,he⟩

theorem SuperDensity.prod [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : SuperDensity μ ν) (hρ : SuperDensity ρ σ) :
    SuperDensity (μ.prod ρ) (ν.prod σ) := by
  obtain ⟨p,hp,f,hf,hfi,hfp,rfl⟩ := hμ
  obtain ⟨q,hq,g,hg,hgi,hgp,rfl⟩ := hρ
  let r := min p q
  have hr : 2 < r := lt_min hp hq
  have hr' : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith : 0 < r)).ne'
  have hm : Measurable (fun z : α × β ↦ f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have he := (quasiMeasurePreserving_fst (ν := ρ)).ae hfp
  have hk := (quasiMeasurePreserving_snd (μ := μ)).ae hgp
  refine ⟨r,hr,_,hm,?_,(he.and hk).mono (fun _ hx ↦ mul_pos hx.1 hx.2),?_⟩
  · have hf' : MemLp f (ENNReal.ofReal r) μ :=
      hfi.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hg' : MemLp g (ENNReal.ofReal r) ρ :=
      hgi.mono_exponent (ENNReal.ofReal_le_ofReal (min_le_right _ _))
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hr' ENNReal.ofReal_ne_top]
    simp_rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact hf'.integrable_norm_rpow'.mul_prod hg'.integrable_norm_rpow'
  · rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
    exact withDensity_congr_ae (he.mono fun _ hx ↦ (ENNReal.ofReal_mul hx.le).symm)

theorem SuperDensity.transport (h : SuperDensity μ ν)
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ρ) : SuperDensity ρ (ν.map e) := by
  obtain ⟨p,hp,f,hf,hfi,hfp,rfl⟩ := h
  have hi := he.symm e
  have hm := hf.comp e.symm.measurable
  refine ⟨p,hp,f ∘ e.symm,hm,hfi.comp_measurePreserving hi,hi.quasiMeasurePreserving.ae hfp,?_⟩
  ext1 A hA
  rw [Measure.map_apply e.measurable hA,withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA,← he.map_eq,setLIntegral_map hA hm.ennreal_ofReal e.measurable]
  simp

theorem SuperDensity.paired {ν : Measure (α × α)} {σ : Measure (β × β)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : SuperDensity (μ.prod μ) ν) (hρ : SuperDensity (ρ.prod ρ) σ) :
    SuperDensity ((μ.prod ρ).prod (μ.prod ρ)) ((ν.prod σ).map (pairShuffle α β)) :=
  (hμ.prod hρ).transport _ (pairShuffle_preserving μ ρ)

#print axioms SuperDensity.toL2
#print axioms SuperDensity.paired
end
end KiwiLean.P4a
