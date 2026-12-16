import KiwiLean.R403BrunnMinkowski
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Measure
import Mathlib.Topology.Order.MonotoneContinuity

/-! # R403 §6: directional volume quantiles of a convex body

A linear cut of a full-dimensional compact convex set sweeps continuously
and strictly through all masses between the two support levels. Parameterize
cuts by the d-th root of their volume to linearize Brunn–Minkowski.
-/
set_option autoImplicit false

open MeasureTheory Set Module Filter Topology
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f : E →L[ℝ] ℝ}

def lowerCut (K : Set E) (f : E →L[ℝ] ℝ) (a : ℝ) : Set E :=
  {x | x ∈ K ∧ f x ≤ a}

theorem lowerCut_subset (K : Set E) (f : E →L[ℝ] ℝ) (a : ℝ) : lowerCut K f a ⊆ K :=
  fun _ h => h.1

theorem lowerCut_compact (hK : IsCompact K) (f : E →L[ℝ] ℝ) (a : ℝ) :
    IsCompact (lowerCut K f a) := hK.inter_right (isClosed_le f.continuous continuous_const)

theorem lowerCut_nonempty {a : ℝ} (ha : a ∈ f '' K) : (lowerCut K f a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x,hx,le_rfl⟩

/-- All relatively open slices meeting K also meet the interior of K. -/
theorem meets_body_interior (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ K) (hxU : x ∈ U) :
    (U ∩ interior K).Nonempty := by
  have hh : x ∈ closure (interior K) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  exact mem_closure_iff.mp hh U ho hxU

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem level_mass_zero (hf : f ≠ 0) (a : ℝ) :
    μ {x | f x = a} = 0 := by
  by_cases he : ∃ w, f w = a
  · obtain ⟨w,hw⟩ := he
    have hk : LinearMap.ker f.toLinearMap ≠ ⊤ := by
      intro hk
      exact hf (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp hk))
    have hsub : {x | f x = a} ⊆ (fun x => x + -w) ⁻¹' (f.ker : Set E) := by
      intro x hx
      change f (x + -w) = 0
      rw [map_add,map_neg,hw,show f x = a from hx,add_neg_cancel]
    refine measure_mono_null hsub ?_
    rw [measure_preimage_add_right, Measure.addHaar_submodule _ _ hk]
  · rw [show {x | f x = a} = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun x h => he ⟨x,h⟩),measure_empty]

theorem lowerCut_continuous (hK : IsCompact K) (hf : f ≠ 0) :
    Continuous (fun a : ℝ => μ.real (lowerCut K f a)) := by
  let F (a : ℝ) := {x | f x ≤ a}.indicator (1 : E → ℝ)
  have hm (a : ℝ) : MeasurableSet {x | f x ≤ a} :=
    measurableSet_le f.continuous.measurable measurable_const
  have he : (fun a : ℝ => μ.real (lowerCut K f a)) =
      fun a => ∫ x, F a x ∂μ.restrict K := by
    funext a
    unfold F
    rw [integral_indicator_one (hm a), measureReal_restrict_apply (hm a), inter_comm]
    rfl
  rw [he]
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  apply continuous_iff_continuousAt.mpr
  intro a
  refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ))
    (.of_forall fun b => (measurable_const.indicator (hm b)).aestronglyMeasurable)
    (.of_forall fun b => .of_forall fun x => ?_) (integrable_const _) ?_
  · by_cases hx : f x ≤ b <;> simp [F, hx]
  have hn : ∀ᵐ x ∂μ.restrict K, f x ≠ a := by
    rw [ae_iff]
    simp only [not_not]
    exact ((Measure.restrict_le_self _).trans_eq (level_mass_zero μ hf a)).antisymm zero_le
  filter_upwards [hn] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · have eq : (fun _ : ℝ => (1 : ℝ)) =ᶠ[𝓝 a] (fun b => F b x) := by
      filter_upwards [lt_mem_nhds h] with b hb
      simp [F,hb.le]
    exact continuousAt_const.congr_of_eventuallyEq eq.symm
  · have eq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 a] (fun b => F b x) := by
      filter_upwards [gt_mem_nhds h] with b hb
      simp [F,hb.not_ge]
    exact continuousAt_const.congr_of_eventuallyEq eq.symm

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lowerCut_mass_mono (hK : IsCompact K) (f : E →L[ℝ] ℝ) :
    Monotone (fun a => volumeRoot μ (lowerCut K f a)) := by
  intro a b hab
  exact volumeRoot_mono μ (fun _ hx => ⟨hx.1,hx.2.trans hab⟩)
    (lowerCut_compact hK f b).measure_ne_top

omit [FiniteDimensional ℝ E] in
theorem lowerCut_strict (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (f : E →L[ℝ] ℝ) :
    StrictMonoOn (fun a => volumeRoot μ (lowerCut K f a)) (f '' K) := by
  intro a ha b hb hab
  let U := f ⁻¹' Ioo a b
  let V := U ∩ interior K
  have hU : IsOpen U := isOpen_Ioo.preimage f.continuous
  have hV : IsOpen V := hU.inter isOpen_interior
  have hint : Set.OrdConnected (f '' K) := (hc.linear_image f.toLinearMap).ordConnected
  obtain ⟨x,hx,hx'⟩ := hint.out ha hb
    (show (a+b)/2 ∈ Icc a b by constructor <;> linarith)
  have hpos : V.Nonempty := meets_body_interior hc hi hU hx
    (show f x ∈ Ioo a b by rw [hx']; constructor <;> linarith)
  have hfin : μ V ≠ ⊤ := measure_ne_top_of_subset (fun _ h => interior_subset h.2) hK.measure_ne_top
  have hmass := ENNReal.toReal_pos (hV.measure_pos μ hpos).ne' hfin
  have hsub : lowerCut K f a ∪ V ⊆ lowerCut K f b := by
    rintro z (h|h)
    · exact ⟨h.1,h.2.trans hab.le⟩
    · exact ⟨interior_subset h.2,h.1.2.le⟩
  have hdis : Disjoint (lowerCut K f a) V :=
    disjoint_left.mpr fun _ hz hv => hv.1.1.not_ge hz.2
  have hb' := measureReal_mono (μ := μ) hsub (lowerCut_compact hK f b).measure_ne_top
  rw [measureReal_union hdis hV.measurableSet (lowerCut_compact hK f a).measure_ne_top hfin] at hb'
  exact Real.rpow_lt_rpow measureReal_nonneg
    ((lt_add_of_pos_right _ hmass).trans_le hb') (by positivity)

theorem lowerCut_add_opposite (hK : IsCompact K) (hf : f ≠ 0) (a : ℝ) :
    μ.real (lowerCut K f a) + μ.real (lowerCut K (-f) (-a)) = μ.real K := by
  have he : lowerCut K f a ∪ lowerCut K (-f) (-a) = K := by
    ext x
    change (x ∈ K ∧ f x ≤ a) ∨ (x ∈ K ∧ -f x ≤ -a) ↔ x ∈ K
    rw [neg_le_neg_iff]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (le_total (f x) a).imp (And.intro hx) (And.intro hx)⟩
  have hd : AEDisjoint μ (lowerCut K f a) (lowerCut K (-f) (-a)) :=
    measure_mono_null (fun x hx => le_antisymm hx.1.2 (neg_le_neg_iff.mp hx.2.2))
      (level_mass_zero μ hf a)
  rw [← measureReal_union₀ (lowerCut_compact hK (-f) (-a)).measurableSet.nullMeasurableSet
    hd (lowerCut_compact hK f a).measure_ne_top (lowerCut_compact hK (-f) (-a)).measure_ne_top,he]

/-- Every level of the d-th root of cut volume has a unique offset between
the support extrema. These offsets depend continuously on the level. -/
theorem exists_cut_quantile (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (hf : f ≠ 0) :
    ∃ q : ℝ → ℝ, ContinuousOn q (Icc 0 (volumeRoot μ K)) ∧
      ∀ s ∈ Icc 0 (volumeRoot μ K), q s ∈ f '' K ∧ volumeRoot μ (lowerCut K f (q s)) = s := by
  classical
  let F (a : ℝ) := volumeRoot μ (lowerCut K f a)
  let R := volumeRoot μ K
  have hF : StrictMonoOn F (f '' K) := lowerCut_strict μ hd hK hc hi f
  have hcont : Continuous F :=
    (lowerCut_continuous μ hK hf).rpow_const (fun _ => Or.inr (by positivity))
  have hn := hi.mono interior_subset
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn f.continuous.continuousOn
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hn f.continuous.continuousOn
  have hlo : F (f x) = 0 := by
    have hz : μ (lowerCut K f (f x)) = 0 :=
      measure_mono_null (fun _ h => le_antisymm h.2 (hmin h.1))
        (level_mass_zero μ hf _)
    unfold F volumeRoot Measure.real
    rw [hz,ENNReal.toReal_zero,Real.zero_rpow (by positivity)]
  have hhi : F (f y) = R := by
    have he : lowerCut K f (f y) = K :=
      Subset.antisymm (lowerCut_subset _ _ _) (fun _ h => ⟨h,hmax h⟩)
    unfold F R
    rw [he]
  have hs : ∀ s ∈ Icc 0 R, ∃ a ∈ f '' K, F a = s := by
    have hp : IsPreconnected (f '' K) := (hc.linear_image f.toLinearMap).isPreconnected
    intro s hs
    exact hp.intermediate_value (mem_image_of_mem f hx) (mem_image_of_mem f hy)
      hcont.continuousOn (by rw [hlo,hhi]; exact hs)
  choose! q hq hvol using hs
  have hsm : StrictMonoOn q (Icc 0 R) := by
    intro s hs t ht hst
    exact (hF.lt_iff_lt (hq s hs) (hq t ht)).mp (by rwa [hvol s hs,hvol t ht])
  have him : q '' Icc 0 R = f '' K := by
    refine Subset.antisymm (image_subset_iff.mpr fun s hs => hq s hs) ?_
    intro z hz
    have hh : F z ∈ Icc 0 R :=
      ⟨volumeRoot_nonneg μ _,volumeRoot_mono μ (lowerCut_subset _ _ _) hK.measure_ne_top⟩
    exact ⟨F z,hh,hF.injOn (hq _ hh) hz (hvol _ hh)⟩
  let _ : Set.OrdConnected (q '' Icc 0 R) := by
    rw [him]
    exact (hc.linear_image f.toLinearMap).ordConnected
  refine ⟨q,continuousOn_iff_continuous_domRestrict.mpr ?_,fun s hs => ⟨hq s hs,hvol s hs⟩⟩
  exact continuous_subtype_val.comp (StrictMonoOn.orderIso q (Icc 0 R) hsm).continuous

end KiwiLean.R403
end

