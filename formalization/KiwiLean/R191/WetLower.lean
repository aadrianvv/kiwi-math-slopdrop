import KiwiLean.R191.CapRelation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # R191 §5: the wet part has volume at least its threshold

The offset of a nonzero cutting functional sweeps continuously from
the whole container to the empty cap. This proves the literal lower
bound used to absorb the tails of the Poisson law. An exact-volume cut
parallel to a larger cap lies inside it. In particular every newly wet
point has at least the old threshold in common-cap partners already wet.
-/
set_option autoImplicit false

open MeasureTheory Set Module Filter
open scoped ENNReal Topology

noncomputable section
namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}

theorem continuous_cap_volume (hK : μ K ≠ ⊤) {l : E →L[ℝ] ℝ} (hl : l ≠ 0) :
    Continuous (fun a : ℝ => μ.real {x | x ∈ K ∧ a ≤ l x}) := by
  let F (a : ℝ) := {x | a ≤ l x}.indicator (1 : E → ℝ)
  have hm (a : ℝ) : MeasurableSet {x | a ≤ l x} := measurableSet_le measurable_const l.continuous.measurable
  have he : (fun a : ℝ => μ.real {x | x ∈ K ∧ a ≤ l x}) =
      fun a => ∫ x, F a x ∂μ.restrict K := by
    funext a
    unfold F
    rw [integral_indicator_one (hm a), measureReal_restrict_apply (hm a), inter_comm]
    rfl
  rw [he]
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK
  apply continuous_iff_continuousAt.mpr
  intro a
  refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
    (.of_forall fun b => (measurable_const.indicator (hm b)).aestronglyMeasurable)
    (.of_forall fun b => .of_forall fun x => ?_) (integrable_const _) ?_
  · by_cases hx : b ≤ l x <;> simp [F, hx]
  have hne : (l,a) ≠ (0 : CutParams E) := fun h => hl (congrArg Prod.fst h)
  have hn : ∀ᵐ x ∂μ.restrict K, a ≠ l x := by
    rw [ae_iff]
    simp only [not_not]
    exact ((Measure.restrict_le_self _).trans_eq (measure_cut_boundary_zero μ hne)).antisymm zero_le
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · have eq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 a] (fun b => F b x) := by
      filter_upwards [gt_mem_nhds h] with b hb
      simp [F,hb.le]
    exact continuousAt_const.congr_of_eventuallyEq eq.symm
  · have eq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 a] (fun b => F b x) := by
      filter_upwards [lt_mem_nhds h] with b hb
      simp [F,hb.not_ge]
    exact continuousAt_const.congr_of_eventuallyEq eq.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_nonzero_cut (hd : 0 < finrank ℝ E) :
    ∃ l : E →L[ℝ] ℝ, l ≠ 0 := by
  let := Module.nontrivial_of_finrank_pos hd
  obtain ⟨l,hl,_⟩ := exists_dual_vector' ℝ (0 : E)
  exact ⟨l,fun h => by simp [h] at hl⟩

theorem exists_cut_volume {l : E →L[ℝ] ℝ} (hl : l ≠ 0) (hK : IsCompact K)
    {t : ℝ} (ht : t ∈ Icc 0 (μ.real K)) :
    ∃ a : ℝ, μ.real {x | x ∈ K ∧ a ≤ l x} = t := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn l.continuous.continuousOn
  have hlow : {x | x ∈ K ∧ -R ≤ l x} = K := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,(abs_le.mp (hR x h)).1⟩⟩
  have hhigh : {x | x ∈ K ∧ R+1 ≤ l x} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    exact (lt_add_one R).not_ge (h.2.trans (abs_le.mp (hR x h.1)).2)
  obtain ⟨a,ha⟩ := intermediate_value_univ (R+1) (-R)
    (continuous_cap_volume μ hK.measure_ne_top hl) (show t ∈ Icc _ _ from by
      rw [hhigh,hlow,measureReal_empty]; exact ht)
  exact ⟨a,ha⟩

theorem exists_cap_volume (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    {t : ℝ} (ht : t ∈ Icc 0 (μ.real K)) :
    ∃ C ∈ smallCaps μ K (ENNReal.ofReal t), μ.real C = t := by
  obtain ⟨l,hl⟩ := exists_nonzero_cut hd
  obtain ⟨a,ha⟩ := exists_cut_volume μ hl hK ht
  let C := {x | x ∈ K ∧ a ≤ l x}
  have hfin : μ C ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.1) hK.measure_ne_top
  have he : μ C = ENNReal.ofReal t := by
    rw [← ha]
    exact (ENNReal.ofReal_toReal hfin).symm
  exact ⟨C,⟨he.le,l,a,rfl⟩,ha⟩

theorem le_wetPart_volume (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    {t : ℝ} (ht : t ∈ Icc 0 (μ.real K)) : t ≤ μ.real (wetPart μ K t) := by
  obtain ⟨C,hC,he⟩ := exists_cap_volume μ hd hK ht
  exact he.symm.le.trans (measureReal_mono (fun x hx => ⟨C,hC,hx⟩)
    (measure_ne_top_of_subset (wetPart_subset μ K t) hK.measure_ne_top))

/-- A nonempty cap of volume strictly larger than `s` contains a subcap
of volume exactly `s`, even when the original cut was constant. -/
theorem exists_subcap_volume (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real K)) {t : ℝ≥0∞}
    {C : Set E} (hC : C ∈ smallCaps μ K t) (hne : C.Nonempty)
    (hlt : s < μ.real C) :
    ∃ B ∈ smallCaps μ K (ENNReal.ofReal s), B ⊆ C ∧ μ.real B = s := by
  obtain ⟨_,l,a,rfl⟩ := hC
  by_cases hl : l = 0
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨B,hB,he⟩ := exists_cap_volume μ hd hK hs
    refine ⟨B,hB,fun y hy => ⟨smallCaps_subset hB hy,?_⟩,he⟩
    simpa [hl] using hx.2
  obtain ⟨b,hb⟩ := exists_cut_volume μ hl hK hs
  let B := {x | x ∈ K ∧ b ≤ l x}
  have hfin : μ B ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.1) hK.measure_ne_top
  have he : μ B = ENNReal.ofReal s := by
    rw [← hb]
    exact (ENNReal.ofReal_toReal hfin).symm
  have hab : a ≤ b := by
    by_contra! h
    apply hlt.not_ge
    rw [← hb]
    exact measureReal_mono (fun _ hx => ⟨hx.1,h.le.trans hx.2⟩) hfin
  exact ⟨B,⟨he.le,l,b,rfl⟩,fun _ hx => ⟨hx.1,hab.trans hx.2⟩,hb⟩

/-- Newly wet points see an entire smaller cap in the old wet part.
This is the pointwise input to the common-cap operator comparison. -/
theorem le_capPartners_inter_wetPart (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    {s t : ℝ} (hs : s ∈ Icc 0 (μ.real K)) {x : E}
    (hx : x ∈ wetPart μ K t \ wetPart μ K s) :
    s ≤ μ.real (capPartners μ K (ENNReal.ofReal t) x ∩ wetPart μ K s) := by
  obtain ⟨⟨C,hC,hx⟩,hn⟩ := hx
  have hlt : s < μ.real C := by
    by_contra! h
    apply hn
    have hfin : μ C ≠ ⊤ := measure_ne_top_of_subset (smallCaps_subset hC) hK.measure_ne_top
    exact ⟨C,⟨(ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal h),hC.2⟩,hx⟩
  obtain ⟨B,hB,hsub,hvol⟩ := exists_subcap_volume μ hd hK hs hC ⟨x,hx⟩ hlt
  exact hvol.symm.le.trans (measureReal_mono
    (fun y hy => ⟨⟨C,hC,hx,hsub hy⟩,⟨B,hB,hy⟩⟩)
    (measure_ne_top_of_subset (fun _ h => wetPart_subset μ K s h.2) hK.measure_ne_top))

end KiwiLean.R191
end
