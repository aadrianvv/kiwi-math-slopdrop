import KiwiLean.R191.BinomialVariance

/-!
# R191 (2) from the common-cap operator: analytic comparison

Test the proved operator bound against the indicators of A = W(t) ∖ W(s)
and B = W(s). Each point in A has at least s partners in B, by cutting
off a nested subcap of volume s. Consequently
  s |A| ≤ C_d t √|A| √|B|,
giving a quadratic scale comparison. This file separates that argument
from the geometric nested-subcap witness.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R191
open IncidentMoments

section Operator

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

private theorem indicatorLpSquare {A : Set X} (ha : MeasurableSet A) :
    MemLp (A.indicator (1 : X → ℝ)) 2 μ ∧
      squareNorm μ (A.indicator (1 : X → ℝ)) = Real.sqrt (μ.real A) := by
  have hb (x : X) : A.indicator (1 : X → ℝ) x ∈ Icc (0:ℝ) 1 := by
    by_cases h : x ∈ A <;> simp [h]
  have hm : Measurable (A.indicator (1 : X → ℝ)) := measurable_const.indicator ha
  have hsq (x : X) : A.indicator (1 : X → ℝ) x ^ 2 = A.indicator (1 : X → ℝ) x := by
    by_cases h : x ∈ A <;> simp [h]
  refine ⟨memLp_of_bounded (Filter.Eventually.of_forall hb) hm.aestronglyMeasurable 2,?_⟩
  simp only [squareNorm,hsq,integral_indicator_one ha]

/-- If every point of A has partner mass at least s in B, a bilinear
operator bound on the kernel controls |A| by a multiple of |B|. -/
theorem incidence_sublevel_comparison {A B : Set X} {R : X × X → ℝ} {s C : ℝ}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hr : Measurable R)
    (hbound : ∀ p, R p ∈ Icc (0:ℝ) 1) (hs : 0 < s) (hop : BilinearBound μ R (C * s))
    (hsection : ∀ x ∈ A, s ≤ ∫ y, R (x,y) * B.indicator (1 : X → ℝ) y ∂μ) :
    μ.real A ≤ C ^ 2 * μ.real B := by
  let f := A.indicator (1 : X → ℝ)
  let g := B.indicator (1 : X → ℝ)
  obtain ⟨hflp,hfsq⟩ := indicatorLpSquare μ ha
  obtain ⟨hglp,hgsq⟩ := indicatorLpSquare μ hb
  have hf : Measurable f := measurable_const.indicator ha
  have hg : Measurable g := measurable_const.indicator hb
  have hfg : Integrable (fun p : X × X => f p.1 * (R p * g p.2)) (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono'
      ((hf.comp measurable_fst).mul (hr.mul (hg.comp measurable_snd))).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      by_cases hp : p.1 ∈ A
      · by_cases hp' : p.2 ∈ B
        · simpa [f,g,hp,hp',Real.norm_of_nonneg (hbound p).1] using (hbound p).2
        · simp [g,hp']
      · simp [f,hp]
  have hint : Integrable (fun x => f x * (∫ y, R (x,y) * g y ∂μ)) μ := by
    simpa only [integral_const_mul] using hfg.integral_prod_left
  have htest := hop f g hflp hglp (indicator_nonneg (fun _ _ => zero_le_one))
    (indicator_nonneg (fun _ _ => zero_le_one))
  change squareNorm μ f = _ at hfsq
  change squareNorm μ g = _ at hgsq
  rw [hfsq,hgsq] at htest
  have hlow : μ.real A * s ≤ ∫ x, f x * (∫ y, R (x,y) * g y ∂μ) ∂μ := by
    rw [← smul_eq_mul,← integral_indicator_const s ha]
    refine integral_mono ((integrable_const _).indicator ha) hint ?_
    intro x
    by_cases hx : x ∈ A
    · simpa [f,g,hx] using hsection x hx
    · simp [f,hx]
  have hmain : μ.real A ≤ C * Real.sqrt (μ.real A) * Real.sqrt (μ.real B) := by
    apply (mul_le_mul_iff_left₀ hs).mp
    convert hlow.trans htest using 1
    ring
  by_cases hz : μ.real A = 0
  · rw [hz]
    exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hpos : 0 < Real.sqrt (μ.real A) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne measureReal_nonneg (Ne.symm hz))
  have hsqrt : Real.sqrt (μ.real A) ≤ C * Real.sqrt (μ.real B) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [Real.mul_self_sqrt measureReal_nonneg]
    convert hmain using 1
    ring
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rwa [Real.sq_sqrt measureReal_nonneg,mul_pow,Real.sq_sqrt measureReal_nonneg] at hp

end Operator

/-- Dimension-only constant for the wet scale comparison. -/
noncomputable def wetFactor (d : ℕ) : ℝ := 1 + (capConstant d)^2

theorem wetFactor_pos (d : ℕ) : 0 < wetFactor d :=
  add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

variable {d : ℕ} {K : Set (Ambient d)} {s t : ℝ}

/-- The inner integral in the wet comparison is the actual volume of
the intersection of the cap partner set with the smaller wet part. -/
theorem capRelation_on_wet (hK : IsClosed K) (s t : ℝ) (x : Ambient d) :
    (∫ y in K, capRelation volume K t (x,y) *
      (wetPart volume K s).indicator (1 : Ambient d → ℝ) y) =
      volume.real (capPartners volume K (ENNReal.ofReal t) x ∩ wetPart volume K s) := by
  let S := capPartners volume K (ENNReal.ofReal t) x
  let W := wetPart volume K s
  have hsw : MeasurableSet (S ∩ W) :=
    (isClosed_capPartners volume hK _ _).measurableSet.inter
      (isClosed_wetPart volume hK _).measurableSet
  have hsub : S ∩ W ⊆ K := inter_subset_right.trans (wetPart_subset volume K s)
  have he (y : Ambient d) : capRelation volume K t (x,y) * W.indicator (1 : Ambient d → ℝ) y =
      (S ∩ W).indicator 1 y := by
    by_cases hy : y ∈ S <;> by_cases hw : y ∈ W <;>
      simp [capRelation, S] at hy ⊢ <;> simp [hy,hw]
  change (∫ y in K, capRelation volume K t (x,y) * W.indicator (1 : Ambient d → ℝ) y) = _
  simp_rw [he]
  rw [integral_indicator_one hsw,measureReal_restrict_apply hsw,inter_eq_left.mpr hsub]

/-- Quadratic scale comparison, conditional only on the pointwise nested
cut witness, without a lower estimate on the total wet volume. -/
theorem wetVolume_comparison_of_partners (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K)
    (hs : 0 < s) (hst : s ≤ t)
    (hp : ∀ x ∈ wetPart volume K t \ wetPart volume K s,
      s ≤ volume.real (capPartners volume K (ENNReal.ofReal t) x ∩ wetPart volume K s)) :
    wetVolume K t ≤ wetFactor d * (t/s)^2 * wetVolume K s := by
  let ν := volume.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let A := wetPart volume K t \ wetPart volume K s
  let B := wetPart volume K s
  have ht := isClosed_wetPart volume hK.isClosed t
  have hb : MeasurableSet B := (isClosed_wetPart volume hK.isClosed s).measurableSet
  have ha : MeasurableSet A := ht.measurableSet.diff hb
  have hop : BilinearBound ν (capRelation volume K t) (capConstant d * (t/s) * s) := by
    rw [mul_assoc,div_mul_cancel₀ _ hs.ne']
    exact capRelation_bilinear hd hK hc (hs.le.trans hst)
  have hw := incidence_sublevel_comparison ν ha hb (measurable_capRelation volume hK.isClosed t)
    (capRelation_bounds volume K t) hs hop (fun x hx => by
      rw [capRelation_on_wet hK.isClosed]
      exact hp x hx)
  have hunion : ν.real (wetPart volume K t) ≤ ν.real A + ν.real B :=
    (measureReal_mono (subset_sdiff_union _ _)).trans (measureReal_union_le A B)
  have hle := hunion.trans (add_le_add_left hw (ν.real B))
  have hev (u : ℝ) : ν.real (wetPart volume K u) = wetVolume K u := by
    unfold ν wetVolume
    rw [measureReal_restrict_apply (isClosed_wetPart volume hK.isClosed u).measurableSet,
      inter_eq_left.mpr (wetPart_subset volume K u)]
  unfold B at hle
  rw [hev,hev] at hle
  apply hle.trans
  have hratio : 1 ≤ (t/s)^2 := one_le_pow₀ ((one_le_div hs).mpr hst)
  have hnonneg : 0 ≤ wetVolume K s := measureReal_nonneg
  unfold wetFactor
  nlinarith [mul_le_mul_of_nonneg_right hratio hnonneg]

/-- Feed the quadratic comparison into the d-dimensional dyadic estimate.
The right-hand side allows all scales r ≥ 1, even when r/m ≥ 1. -/
theorem wetComparison_of_partners (hd : 2 ≤ d) (hK : IsCompact K) (hc : Convex ℝ K)
    {m : ℝ} (hm : 1 ≤ m)
    (hp : ∀ r : ℝ, 1 ≤ r → ∀ x ∈ wetPart volume K (r/m) \ wetPart volume K (1/m),
      1/m ≤ volume.real (capPartners volume K (ENNReal.ofReal (r/m)) x ∩ wetPart volume K (1/m))) :
    WetComparison K m (wetFactor d) := by
  intro r hr
  have hm' := zero_lt_one.trans_le hm
  have h := wetVolume_comparison_of_partners (by omega : 0 < d) hK hc
    (one_div_pos.mpr hm') (div_le_div_of_nonneg_right hr hm'.le) (hp r hr)
  rw [div_div_div_cancel_right₀ hm'.ne',div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) (wetFactor_pos d).le)
    measureReal_nonneg)

#print axioms wetComparison_of_partners

end KiwiLean.R191
