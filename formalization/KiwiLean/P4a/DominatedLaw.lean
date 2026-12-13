import KiwiLean.P4a.PositiveLimit
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Transfer square integrability by domination and a.e. strict positivity
by a countable cover of paths by translates of the surviving event. -/
namespace KiwiLean.P4a
open MeasureTheory Measure Filter Set
open scoped ENNReal
noncomputable section

variable {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω] {μ ν ρ : Measure E}

theorem EquivalentL2.restrict (h : EquivalentL2 μ ν) {D : Set E} (hD : MeasurableSet D) :
    EquivalentL2 (μ.restrict D) (ν.restrict D) := by
  obtain ⟨f,hm,hf,hp,rfl⟩ := h
  exact ⟨f,hm,hf.restrict D,ae_restrict_of_ae hp,restrict_withDensity hD _⟩

theorem EquivalentL2.dominated [IsFiniteMeasure μ] (h : EquivalentL2 μ ν) (hle : ρ ≤ ν) :
    MemLp (fun x ↦ (ρ.rnDeriv μ x).toReal) 2 μ := by
  obtain ⟨f,_,hf,hp,rfl⟩ := h
  have he : ρ.rnDeriv μ ≤ᵐ[μ] (fun x ↦ ENNReal.ofReal (f x)) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_rnDeriv _ _) ?_
    intro A hA _
    rw [← withDensity_apply _ hA]
    rw [← withDensity_apply _ hA]
    exact (withDensity_rnDeriv_le ρ μ A).trans (hle A)
  refine hf.mono' (measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable ?_
  filter_upwards [he,hp] with x hx hpx
  rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hpx.le)

theorem EquivalentL2.cut [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (h : EquivalentL2 μ ν) (hle : ρ ≤ ν) (hs : μ ≪ ρ) : EquivalentL2 μ ρ := by
  have hr := (absolutelyContinuous_of_le hle).trans h.equivalent.1
  refine ⟨_,(measurable_rnDeriv ρ μ).ennreal_toReal,h.dominated hle,?_,?_⟩
  · filter_upwards [rnDeriv_pos' hs,rnDeriv_lt_top ρ μ] with x hx hy
    exact ENNReal.toReal_pos hx.ne' hy.ne
  · refine (withDensity_rnDeriv_eq _ _ hr).symm.trans (withDensity_congr_ae ?_)
    exact (rnDeriv_lt_top ρ μ).mono (fun _ hx ↦ (ENNReal.ofReal_toReal hx.ne).symm)

theorem EquivalentL2.killed [IsFiniteMeasure μ] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : Ω → E} {D : Set E} {A : Set Ω} {V : ℕ → Set Ω}
    (h : EquivalentL2 μ (P.map Z)) (hZ : Measurable Z) (hD : MeasurableSet D)
    (hs : ∀ᵐ ω ∂P, ω ∈ A → Z ω ∈ D)
    (hc : ∀ᵐ ω ∂P, Z ω ∈ D → ∃ n, ω ∈ V n)
    (ht : ∀ n, (P.restrict (V n)).map Z ≪ (P.restrict A).map Z) :
    EquivalentL2 (μ.restrict D) ((P.restrict A).map Z) := by
  apply (h.restrict hD).cut
  · rw [Measure.restrict_map hZ hD]
    exact Measure.map_mono (restrict_mono' hs le_rfl) hZ
  refine (h.equivalent.2.restrict D).trans ?_
  rw [Measure.restrict_map hZ hD]
  apply AbsolutelyContinuous.mk
  intro B hB hzero
  rw [Measure.map_apply hZ hB,restrict_apply (hZ hB)]
  have he (n : ℕ) : P (Z ⁻¹' B ∩ V n) = 0 := by
    have hh := ht n hzero
    rwa [Measure.map_apply hZ hB,restrict_apply (hZ hB)] at hh
  refine measure_mono_null_ae ?_ (measure_iUnion_null he)
  filter_upwards [hc] with ω hω hmem
  obtain ⟨n,hn⟩ := hω hmem.2
  exact mem_iUnion.mpr ⟨n,hmem.1,hn⟩

#print axioms EquivalentL2.dominated
#print axioms EquivalentL2.killed
end
end KiwiLean.P4a
