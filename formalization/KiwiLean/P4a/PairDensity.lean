import KiwiLean.P4a.PositiveLimit
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Pairing independent families, then regrouping the coordinates by time. -/
namespace KiwiLean.P4a
open MeasureTheory Measure Filter
noncomputable section

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

theorem EquivalentL2.prod {μ ν : Measure α} {ρ σ : Measure β} [SFinite μ] [SFinite ρ]
    (hμ : EquivalentL2 μ ν) (hρ : EquivalentL2 ρ σ) :
    EquivalentL2 (μ.prod ρ) (ν.prod σ) := by
  obtain ⟨f,hf,hf2,hfp,rfl⟩ := hμ
  obtain ⟨g,hg,hg2,hgp,rfl⟩ := hρ
  have hm : Measurable (fun p : α × β ↦ f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hp := (quasiMeasurePreserving_fst (ν := ρ)).ae hfp
  have hq := (quasiMeasurePreserving_snd (μ := μ)).ae hgp
  refine ⟨_,hm,?_,(hp.and hq).mono (fun _ hx ↦ mul_pos hx.1 hx.2),?_⟩
  · rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    simp_rw [mul_pow]
    exact hf2.integrable_sq.mul_prod hg2.integrable_sq
  · rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
    exact withDensity_congr_ae (hp.mono fun _ hx ↦ (ENNReal.ofReal_mul hx.le).symm)

theorem EquivalentL2.transport {μ ν : Measure α} {ρ : Measure β} (h : EquivalentL2 μ ν)
    (e : α ≃ᵐ β) (he : MeasurePreserving e μ ρ) : EquivalentL2 ρ (ν.map e) := by
  obtain ⟨f,hf,hf2,hfp,rfl⟩ := h
  have hi := he.symm e
  have hm := hf.comp e.symm.measurable
  refine ⟨f ∘ e.symm,hm,hf2.comp_measurePreserving hi,hi.quasiMeasurePreserving.ae hfp,?_⟩
  ext1 A hA
  rw [Measure.map_apply e.measurable hA,withDensity_apply _ (e.measurable hA),
    withDensity_apply _ hA,← he.map_eq,setLIntegral_map hA hm.ennreal_ofReal e.measurable]
  simp

def pairShuffle (α β : Type) [MeasurableSpace α] [MeasurableSpace β] :
    ((α × α) × (β × β)) ≃ᵐ ((α × β) × (α × β)) where
  toEquiv := Equiv.prodProdProdComm _ _ _ _
  measurable_toFun := by
    exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun := by
    exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)

private theorem assoc_swap (μ : Measure α) (ρ : Measure β) (τ : Measure γ)
    [SFinite μ] [SFinite ρ] [SFinite τ] :
    MeasurePreserving (fun p : α × β × γ ↦ (p.2.1,p.1,p.2.2))
      (μ.prod (ρ.prod τ)) (ρ.prod (μ.prod τ)) :=
  (measurePreserving_prodAssoc ρ μ τ).comp
    ((measurePreserving_swap.prod (MeasurePreserving.id τ)).comp
      ((measurePreserving_prodAssoc μ ρ τ).symm _))

theorem pairShuffle_preserving (μ : Measure α) (ρ : Measure β)
    [SFinite μ] [SFinite ρ] :
    MeasurePreserving (pairShuffle α β) ((μ.prod μ).prod (ρ.prod ρ))
      ((μ.prod ρ).prod (μ.prod ρ)) :=
  ((measurePreserving_prodAssoc μ ρ (μ.prod ρ)).symm _).comp
    (((MeasurePreserving.id μ).prod (assoc_swap μ ρ ρ)).comp
      (measurePreserving_prodAssoc μ μ (ρ.prod ρ)))

theorem EquivalentL2.paired {μ : Measure α} {ν : Measure (α × α)} {ρ : Measure β}
    {σ : Measure (β × β)} [SFinite μ] [SFinite ρ]
    (hμ : EquivalentL2 (μ.prod μ) ν) (hρ : EquivalentL2 (ρ.prod ρ) σ) :
    EquivalentL2 ((μ.prod ρ).prod (μ.prod ρ)) ((ν.prod σ).map (pairShuffle α β)) :=
  (hμ.prod hρ).transport _ (pairShuffle_preserving μ ρ)

#print axioms EquivalentL2.paired
end
end KiwiLean.P4a
