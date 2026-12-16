import KiwiLean.R191.LaplaceGram
import KiwiLean.R191.CommonCapKernel
import KiwiLean.R191.CapRelation
import KiwiLean.R191.KernelDomination

/-! R191 §2: the L² estimate for the actual common-cap relation and
both moments of the partner volume, with explicit dimension-only constants.
The kernel comparison and Gram factorization both stay in extended
nonnegative reals, including on exceptional boundary pairs. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Real

namespace KiwiLean.R191
open IncidentMoments

variable {d : ℕ} {K : Set (Ambient d)} {t : ℝ}

theorem capRelation_bilinear (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K) (ht : 0 ≤ t) :
    BilinearBound (volume.restrict K) (capRelation volume K t) (capConstant d * t) := by
  let c : ℝ := 2 * d.factorial * t
  have hc0 : 0 ≤ c := by unfold c; positivity
  have hd0 := (capConstant_pos d).le
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hdom : ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict K),
      ENNReal.ofReal (capRelation volume K t p) ≤ ENNReal.ofReal c * capKernel K p.1 p.2 :=
    ae_commonCap_ofReal_le hK hc ht
  refine bilinearBound_of_lintegral_domination (volume.restrict K)
    (measurable_capRelation volume hK.isClosed t) (capRelation_bounds volume K t)
    (G := fun p => ENNReal.ofReal c * capKernel K p.1 p.2) hdom (mul_nonneg hd0 ht) ?_
  intro f g lf lg nf ng
  obtain ⟨eq, bound⟩ := capKernel_bilinear hd hK lf lg nf ng
  let H (z : Ambient d × Ambient d) :=
    ENNReal.ofReal (f z.1) * capKernel K z.1 z.2 * ENNReal.ofReal (g z.2)
  calc
    _ = ∫⁻ z, ENNReal.ofReal c * H z ∂(volume.restrict K).prod (volume.restrict K) := by
      apply lintegral_congr
      intro z
      unfold H
      ac_rfl
    _ = ENNReal.ofReal c * (∫⁻ z, H z ∂(volume.restrict K).prod (volume.restrict K)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (c * ∫ ξ, capLaplace K f ξ * capLaplace K g ξ) := by
      unfold H
      rw [eq, ENNReal.ofReal_mul hc0]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left bound hc0).trans_eq ?_
      unfold c capConstant
      ring

/-- R191, equation (6). The hypotheses concern only the geometry and
the volume threshold. No operator estimate or measurability remains to
be supplied by the caller. -/
theorem capPartner_moments (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K) (ht : 0 ≤ t) :
    (∫ x in K, volume.real (capPartners volume K (ENNReal.ofReal t) x) ^ 2) ≤
      (capConstant d * t) ^ 2 * volume.real (wetPart volume K t) ∧
    (∫ x in K, volume.real (capPartners volume K (ENNReal.ofReal t) x)) ≤
      capConstant d * t * volume.real (wetPart volume K t) := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have wet := (isClosed_wetPart volume hK.isClosed t).measurableSet
  have moments := incident_moments (volume.restrict K) wet
    (measurable_capRelation volume hK.isClosed t) (capRelation_bounds volume K t)
    (capRelation_supported volume K t) (capRelation_bilinear hd hK hc ht)
  simpa only [degree_capRelation volume hK.isClosed, measureReal_restrict_apply wet,
    inter_eq_left.mpr (wetPart_subset volume K t)] using moments

#print axioms capRelation_bilinear
#print axioms capPartner_moments

end KiwiLean.R191
