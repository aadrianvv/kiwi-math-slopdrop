import KiwiLean.P4e.LastZeroLower
import KiwiLean.P4e.LocalDensityLaw

/-! The two endpoint laws and an actual density for the complete
distribution of the last zero. The explicit estimate at one uses the
expected path maximum; the estimate at zero uses P4a's power saving. -/
namespace KiwiLean.P4e
open Filter Set ProbabilityTheory MeasureTheory KiwiLean.P4b
open scoped Topology ENNReal
noncomputable section

variable {H : ℝ} (F : FBM H)

theorem last_zero_support (hH : 0 < H) (hH' : H < 1) :
    ∀ᵐ ω ∂F.μ, lastZero (F.block 1 ω) ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨D,δ,hD,hd,_,hq⟩ := before_power F hH hH'
  have hl := (hq.approx hD).tendsto_zero (sub_pos.mpr hH') hd
  have hr := (tail_approx F hH hH').tendsto_zero hH (lt_min hH (sub_pos.mpr hH'))
  apply Eventually.and
  · rw [ae_iff]
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    refine le_antisymm (ge_of_tendsto hl ?_) measureReal_nonneg
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine measureReal_mono ?_
    exact fun _ h ↦ lt_of_le_of_lt (not_lt.mp h) hx
  · rw [ae_iff]
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    refine le_antisymm (ge_of_tendsto hr ?_) measureReal_nonneg
    filter_upwards [self_mem_nhdsWithin] with x hx
    refine measureReal_mono ?_
    exact fun _ h ↦ (sub_le_self (1:ℝ) (show 0 < x from hx).le).trans (not_lt.mp h)

theorem last_zero_law (hH : 0 < H) (hH' : H < 1) :
    F.μ.map (lastZero ∘ F.block 1) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (zeroDensity F x))).restrict (Ioo 0 1) := by
  have hm := measurable_lastZero.comp (F.block_measurable 1)
  apply density_of_interval_law
  · exact (ae_map_iff hm.aemeasurable measurableSet_Ioo).mpr (last_zero_support F hH hH')
  · exact fun _ hx hx' ↦ zeroDensity_nonneg F hx hx'
  · intro a b ha hb hab
    refine ⟨density_integrable F ha hb hab,?_⟩
    rw [map_measureReal_apply hm measurableSet_Ico]
    exact density_integral F ha hb hab

theorem last_zero_cdf (hH : 0 < H) (hH' : H < 1) (x : ℝ) :
    F.μ.real {ω | lastZero (F.block 1 ω) ≤ x} = before F x := by
  have hm := measurable_lastZero.comp (F.block_measurable 1)
  change F.μ.real ((lastZero ∘ F.block 1) ⁻¹' Iic x) =
    F.μ.real ((lastZero ∘ F.block 1) ⁻¹' Iio x)
  rw [← map_measureReal_apply hm measurableSet_Iic,← map_measureReal_apply hm measurableSet_Iio,
    last_zero_law F hH hH']
  exact measureReal_congr Iio_ae_eq_Iic.symm

/-- P4e, §§2 and 4. In particular there are no endpoint atoms. -/
theorem last_zero_arcsine_laws (hH : 0 < H) (hH' : H < 1) :
    F.μ.map (lastZero ∘ F.block 1) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (zeroDensity F x))).restrict (Ioo 0 1) ∧
    (∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      RelativePower (fun x ↦ F.μ.real {ω | lastZero (F.block 1 ω) ≤ x}) (1-H) D δ ∧
      RelativePower (zeroDensity F) (-H) ((1-H)*D) (δ/2)) ∧
    0 < lastZeroConstant F ∧
    RelativePower (lastZeroTail F) H (lastZeroConstant F) (min H (1-H)) ∧
    RelativePower (fun x ↦ zeroDensity F (1-x)) (H-1)
      (H*lastZeroConstant F) (min H (1-H)/2) := by
  refine ⟨last_zero_law F hH hH',?_,lastZeroConstant_pos F hH,
    (last_zero_at_one F hH hH').2,last_zero_density_at_one F hH hH'⟩
  simp_rw [last_zero_cdf F hH hH']
  exact last_zero_lower_endpoint F hH hH'

#print axioms last_zero_law
#print axioms last_zero_arcsine_laws
end
end KiwiLean.P4e
