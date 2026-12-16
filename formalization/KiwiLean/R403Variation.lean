import KiwiLean.R403SweepMass

/-!
# R403 §6: vanishing first variation under reflection

Sum the gains covered by the high prisms and subtract the disjoint
low prisms. The matching of opposite supporting section masses makes
each directional coefficient tend to zero. This proves the required
upper first variation directly, without invoking mixed volume theory
or a uniqueness theorem for surface area measure.
-/

set_option autoImplicit false
open MeasureTheory Set Module Filter Topology
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}

private theorem sweep_estimate (hK : IsCompact K) (hc : Convex ℝ K)
    {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) {ι : Type*} [Fintype ι]
    (H : ι → SweepDirection K) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (htw : ∀ i, t ≤ ((H i).f (H i).q - (H i).f (H i).p)/2)
    (hcover : ∀ x ∈ reflectionSweep K t, x ∉ K → ∃ i, (H i).f (H i).q < (H i).f x) :
    μ.real (reflectionSweep K t) ≤ μ.real K + (∑ i, (H i).rate μ H i R t) * t := by
  let G (i : ι) := (H i).gainedPrism R t
  let L (i : ι) := (H i).lostPrism H i t
  let W := reflectionSweep K t
  have hw : IsCompact W := (hK.smul _).add (hK.neg.smul _)
  have hG : W \ K ⊆ ⋃ i, G i := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi⟩ := hcover _ hx hx'
    exact mem_iUnion.mpr ⟨i,(H i).gained_cover hR ⟨ht.le,ht'⟩ hx hi⟩
  have hg (i) : IsCompact (G i) := (H i).compact_prism ((H i).outer_compact R t) isCompact_Icc
  have hge : μ.real (W \ K) ≤ ∑ i, μ.real (G i) :=
    (measureReal_mono hG (isCompact_iUnion hg).measure_ne_top).trans
      (measureReal_iUnion_fintype_le _)
  have hl (i : ι) {x : E} (h : x ∈ L i) := (H i).lost_inside hc H i ht (htw i) h
  have hL : (⋃ i, L i) ⊆ K \ W := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(hl i hi).1,fun h => (hl i hi).2.1.not_ge ((H i).bounds ⟨ht.le,ht'⟩ h).1⟩
  have hdis : Pairwise (Function.onFun Disjoint L) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hx' =>
      (hl j hx').2.1.not_ge ((hl i hx).2.2 j hij.symm)
  have hle : (∑ i, μ.real (L i)) ≤ μ.real (K \ W) := by
    rw [← measureReal_iUnion_fintype hdis (fun i => (H i).lost_measurable hK H i)
      (fun i => measure_ne_top_of_subset (fun _ hx => (hl i hx).1) hK.measure_ne_top)]
    exact measureReal_mono hL (measure_ne_top_of_subset sdiff_subset hK.measure_ne_top)
  have he : (∑ i, (H i).rate μ H i R t) * t = (∑ i, μ.real (G i)) - ∑ i, μ.real (L i) := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ((H i).rate_mul μ hK H i R ht (htw i)).symm
  have h₁ := measureReal_sdiff_add_inter (μ := μ) hK.measurableSet hw.measure_ne_top
  have h₂ := measureReal_sdiff_add_inter (μ := μ) hw.measurableSet hK.measure_ne_top
  rw [inter_comm] at h₂
  rw [he]
  change μ.real W ≤ _
  linarith

/-- Uniform in the prescribed error, with no supplied regularity of
facet areas, mixed-volume formula, or differentiability premise. -/
theorem first_variation (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K) (hb : BalancedSections K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ μ.real ((1-t) • K + t • (-K)) ≤ μ.real K + ε*t := by
  obtain ⟨A,hA,H,he,hcover⟩ := sweep_directions hK hi hV
  let : Fintype A := hA.fintype
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have hinj : Function.Injective (fun i => (H i).f) := by
    intro i j hij
    exact Subtype.ext ((he i).symm.trans (hij.trans (he j)))
  have htend : Tendsto (fun t => ∑ i, (H i).rate μ H i R t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_finsetSum (f := fun i => (H i).rate μ H i R) (a := fun _ => (0:ℝ))
      Finset.univ (fun i _ => (H i).rate_limit μ hK hb hR H i
        (fun j hj he' => hj (hinj he')))
    simpa using hh
  have hwidth : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      t ≤ ((H i).f (H i).q - (H i).f (H i).p)/2 := by
    rw [eventually_all]
    intro i
    exact ((gt_mem_nhds (half_pos (sub_pos.mpr (H i).width))).filter_mono
      nhdsWithin_le_nhds).mono fun _ ht => ht.le
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',hw,hr⟩ :=
    (eventually_mem_nhdsWithin.and (hsmall.and (hwidth.and (htend.eventually (gt_mem_nhds hε))))).exists
  have ht0 : 0 < t := ht
  have ht1 : t ≤ 1 := by linarith
  refine ⟨t,ht0,ht'.le,?_⟩
  exact (sweep_estimate μ hK hc hR H ht0 ht1 hw (hcover t ⟨ht0.le,ht1⟩)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_of_lt hr) ht0.le) _)

#print axioms first_variation

end KiwiLean.R403
