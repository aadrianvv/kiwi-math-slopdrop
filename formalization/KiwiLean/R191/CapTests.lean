import KiwiLean.R191.WeightedTests

/-!
# R191 lower bounds: reducing to a single-cap test

Start with any finite cover of W(s) by caps of volume ≤ t. Give each cap
the weight of the part not covered by earlier caps. For each x the sum
of weights of the caps containing x is at most V_t(x). The common-cap
operator thus controls the variance of the global test. No bound on the
overlap multiplicity of the cover is needed.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace KiwiLean.R191

variable {d m : ℕ} {K : Set (Ambient d)} {t s : ℝ} {C : Fin m → Set (Ambient d)}

private theorem caps_measurable (hK : IsClosed K)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t)) :
    ∀ i, MeasurableSet (C i) := by
  intro i
  obtain ⟨_,l,a,he⟩ := hC i
  rw [he]
  exact hK.measurableSet.inter (measurableSet_le measurable_const l.measurable)

private theorem fresh_caps_volume (hK : IsCompact K)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t)) (T : Finset (Fin m)) :
    volume.real (⋃ i ∈ T, disjointed C i) = ∑ i ∈ T, volume.real (disjointed C i) := by
  have hm := caps_measurable hK.isClosed hC
  refine measureReal_biUnion_finset (fun _ _ _ _ h => disjoint_disjointed C h) ?_ ?_
  · intro i _
    rw [disjointed_apply,Finset.sup_eq_iSup]
    exact (hm i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j)
  · intro i _
    exact (measure_mono ((disjointed_subset C i).trans (smallCaps_subset (hC i)))).trans_lt
      hK.measure_lt_top |>.ne

/-- The assigned weights cover at least the smaller wet volume. -/
theorem wetVolume_le_fresh_caps (hK : IsCompact K)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t))
    (hcover : wetPart volume K s ⊆ ⋃ i, C i) :
    wetVolume K s ≤ ∑ i, volume.real (disjointed C i) := by
  rw [← fresh_caps_volume hK hC]
  simp only [mem_univ,Set.iUnion_true,iUnion_disjointed]
  have hsub : (⋃ i, C i) ⊆ K := Set.iUnion_subset (fun i => smallCaps_subset (hC i))
  exact measureReal_mono hcover ((measure_mono hsub).trans_lt hK.measure_lt_top).ne

/-- At x, all fresh regions for caps containing x lie in its partner set. -/
theorem fresh_caps_pointwise (hK : IsCompact K)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t)) (x : Ambient d) :
    (∑ i, volume.real (disjointed C i) * (C i).indicator (1 : Ambient d → ℝ) x) ≤
      volume.real (capPartners volume K (ENNReal.ofReal t) x) := by
  classical
  let T := univ.filter (fun i => x ∈ C i)
  have he : (∑ i, volume.real (disjointed C i) * (C i).indicator (1 : Ambient d → ℝ) x) =
      ∑ i ∈ T, volume.real (disjointed C i) := by
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : x ∈ C i <;> simp [h]
  rw [he,← fresh_caps_volume hK hC]
  have hsub : capPartners volume K (ENNReal.ofReal t) x ⊆ K := by
    rintro _ ⟨_,h,_,hy⟩
    exact smallCaps_subset h hy
  refine measureReal_mono ?_ ((measure_mono hsub).trans_lt hK.measure_lt_top).ne
  refine Set.iUnion₂_subset fun i hi y hy => ?_
  exact ⟨_,hC i,(mem_filter.mp hi).2,disjointed_subset C i hy⟩

theorem fresh_caps_energy (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K) (ht : 0 ≤ t)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal t)) :
    (∫ x in K, (∑ i, volume.real (disjointed C i) *
      (C i).indicator (1 : Ambient d → ℝ) x)^2) ≤ (capConstant d * t)^2 * wetVolume K t := by
  let ν := volume.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let V (x : Ambient d) := volume.real (capPartners volume K (ENNReal.ofReal t) x)
  have hv : MemLp V 2 ν := by
    have hm : Measurable V := (measurable_capPartners_volume volume hK.isClosed _).ennreal_toReal
    refine MemLp.of_bound hm.aestronglyMeasurable (volume.real K) (Filter.Eventually.of_forall ?_)
    intro x
    rw [Real.norm_of_nonneg (show 0 ≤ V x from measureReal_nonneg)]
    refine measureReal_mono ?_ hK.measure_lt_top.ne
    rintro y ⟨_,hy,_,h⟩
    exact smallCaps_subset hy h
  have hu (i : Fin m) : MemLp ((C i).indicator (1 : Ambient d → ℝ)) 2 ν :=
    (memLp_const (1:ℝ)).indicator (caps_measurable hK.isClosed hC i).nullMeasurableSet
  have hg := memLp_finsetSum univ
    (fun i _ => (hu i).const_mul (volume.real (disjointed C i)))
  refine le_trans (integral_mono hg.integrable_sq hv.integrable_sq ?_)
    (capPartner_moments hd hK hc ht).1
  intro x
  exact pow_le_pow_left₀ (sum_nonneg fun i _ =>
    mul_nonneg measureReal_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) x))
    (fresh_caps_pointwise hK hC x) 2

/-- Uniform energy coefficient for cap masses at most 2/n and pair
expectation bounded by twice n times the intersection mass. -/
noncomputable def testFactor (d : ℕ) := 32 * (capConstant d)^2 * wetFactor d

theorem testFactor_pos (d : ℕ) : 0 < testFactor d :=
  mul_pos (mul_pos (by norm_num) (pow_pos (capConstant_pos d) _)) (wetFactor_pos d)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The probability space may be arbitrary. The hypotheses on H are
one test per cap, uniformly positive centered response, and an upper
bound on pair products in terms of actual cap-intersection volumes. -/
theorem variance_lower_of_cap_tests {F : Ω → ℝ} {H : Fin m → Ω → ℝ} {n δ : ℝ}
    (hd : 0 < d) (hK : IsCompact K) (hc : Convex ℝ K) (hvol : volume K = 1)
    (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (hC : ∀ i, C i ∈ smallCaps volume K (ENNReal.ofReal (2/n)))
    (hcover : wetPart volume K (1/n) ⊆ ⋃ i, C i)
    (hF : MemLp F 2 P) (hH : ∀ i, MemLp (H i) 2 P)
    (hgain : ∀ i, δ ≤ ∫ z, (F z - ∫ y, F y ∂P) * H i z ∂P)
    (hpair : ∀ i j, (∫ z, H i z * H j z ∂P) ≤
      2 * n * (volume.restrict K).real (C i ∩ C j)) :
    δ^2 / testFactor d * n * wetVolume K (1/n) ≤ variance F P := by
  let ν := volume.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let b (i : Fin m) := volume.real (disjointed C i)
  have hb (i : Fin m) : 0 ≤ b i := measureReal_nonneg
  have hn' := zero_lt_one.trans_le hn
  have henergy := weighted_tests_sq_le hb (caps_measurable hK.isClosed hC) hH hpair
  have hsq := fresh_caps_energy hd hK hc (by positivity) hC
  have h1 : volume.real K = 1 := by simp [Measure.real_def,hvol]
  have hcmp := wetVolume_quadratic hd hK hc (one_div_pos.mpr hn')
    (((div_le_one hn').mpr hn).trans_eq h1.symm)
    (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hn'.le)
  rw [div_div_div_cancel_right₀ hn'.ne',div_one] at hcmp
  have hu : (∫ z, (∑ i, b i * H i z)^2 ∂P) ≤ testFactor d / n * wetVolume K (1/n) := by
    refine henergy.trans <| (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*n)).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcmp (sq_nonneg _))
      (by positivity : 0 ≤ 2*n)).trans_eq ?_
    unfold testFactor
    field_simp
    ring
  have hpos := testFactor_pos d
  let r := δ * n / testFactor d
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : wetVolume K (1/n) ≤ ∑ i, b i := wetVolume_le_fresh_caps hK hC hcover
  have hx := weighted_tests_variance hF hb hH hgain hu hr
  refine le_trans ?_ hx
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hδ)
    (show 0 ≤ 2 * r by positivity)
  refine le_trans ?_ (sub_le_sub hl le_rfl)
  unfold r
  apply le_of_eq
  field_simp
  ring

end KiwiLean.R191
