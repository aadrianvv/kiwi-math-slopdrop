import KiwiLean.R403Prism
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# R403 §6: limiting bases of the outer and inner prisms

The gained strips have bases in shrinking neighborhoods of the high
supporting sections. Trim the low sections along the other moving
walls to permit disjoint inner prisms. The removed boundaries are null
because distinct normalized directions are transverse.
-/

set_option autoImplicit false
open MeasureTheory Set Module Filter Topology Metric
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

private theorem limit_of_bounded_sets {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A : ℝ → Set X} {B U : Set X} (hm : ∀ t, MeasurableSet (A t))
    (hb : MeasurableSet B) (hu : MeasurableSet U) (hf : ν U ≠ ⊤)
    (hs : ∀ t, A t ⊆ U)
    (hl : ∀ᵐ v ∂ν, ∀ᶠ t in 𝓝[>] (0:ℝ), v ∈ A t ↔ v ∈ B) :
    Tendsto (fun t => ν.real (A t)) (𝓝[>] (0:ℝ)) (𝓝 (ν.real B)) := by
  let F (t : ℝ) := (A t).indicator (1 : X → ℝ)
  let g := U.indicator (1 : X → ℝ)
  have hg : Integrable g ν := by
    exact (integrable_indicator_iff hu).mpr (integrableOn_const hf)
  have hbnd (t : ℝ) (x : X) : ‖F t x‖ ≤ g x := by
    by_cases h : x ∈ A t
    · simp [F,g,h,hs t h]
    · by_cases h' : x ∈ U <;> simp [F,g,h,h']
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (F := F) (f := B.indicator (1 : X → ℝ)) g
    (Eventually.of_forall fun t => (measurable_const.indicator (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (hbnd t)) hg (by
      filter_upwards [hl] with v hv
      apply tendsto_const_nhds.congr'
      filter_upwards [hv] with t ht
      by_cases h : v ∈ B <;> simp [F,ht,h])
  simpa only [F,integral_indicator_one hb,integral_indicator_one (hm _)] using ht

namespace SweepDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (D : SweepDirection K) {ι : Type*}

def faceBase (y : E) : Set D.f.ker := {v | y + (v:E) ∈ K}

def outerRadius (R : ℝ) := R + ‖D.q‖ + ‖D.axis‖

def outerBase (R t : ℝ) : Set D.f.ker :=
  {v | v ∈ closedBall 0 (D.outerRadius R) ∧
    infDist (D.q + (v:E)) K ≤ t * (2*R + ‖D.axis‖)}

/-- Trimming by depth twice the displacement leaves enough room to
contract the base by as much as one half without losing disjointness. -/
def innerBase (H : ι → SweepDirection K) (i : ι) (t : ℝ) : Set D.f.ker :=
  {v | D.p + (v:E) ∈ K ∧
    ∀ j, j ≠ i → (H j).f (H j).p + 2*t ≤ (H j).f (D.p + (v:E))}

theorem face_closed (hK : IsClosed K) (y : E) : IsClosed (D.faceBase y) :=
  hK.preimage (continuous_const.add continuous_subtype_val)

theorem face_bound {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) {y : E} :
    D.faceBase y ⊆ closedBall 0 (R + ‖y‖) := by
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  change ‖(v:E)‖ ≤ R + ‖y‖
  calc
    _ = ‖(y+(v:E)) - y‖ := by rw [add_sub_cancel_left]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (hR _ hv) _)

theorem inner_closed (hK : IsClosed K) (H : ι → SweepDirection K) (i : ι) (t : ℝ) :
    IsClosed (D.innerBase H i t) := by
  change IsClosed (D.faceBase D.p ∩ {v : D.f.ker |
    ∀ j, j ≠ i → (H j).f (H j).p + 2*t ≤ (H j).f (D.p + (v:E))})
  apply (D.face_closed hK D.p).inter
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((H j).f.continuous.comp
      (continuous_const.add continuous_subtype_val))

variable [FiniteDimensional ℝ E]

theorem outer_compact (R t : ℝ) : IsCompact (D.outerBase R t) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le ((continuous_infDist_pt K).comp (continuous_const.add continuous_subtype_val))
      continuous_const)

theorem inner_compact (hK : IsCompact K) (H : ι → SweepDirection K) (i : ι) (t : ℝ) :
    IsCompact (D.innerBase H i t) := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  exact (isCompact_closedBall _ _).of_isClosed_subset (D.inner_closed hK.isClosed H i t)
    (fun v hv => D.face_bound hR (y := D.p) hv.1)

variable [MeasurableSpace E] [BorelSpace E]

theorem outer_limit (hK : IsCompact K) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R) :
    Tendsto (fun t => D.tangentMeasure.real (D.outerBase R t)) (𝓝[>] (0:ℝ))
      (𝓝 (D.tangentMeasure.real (D.faceBase D.q))) := by
  refine limit_of_bounded_sets (fun t => (D.outer_compact R t).measurableSet)
    (D.face_closed hK.isClosed D.q).measurableSet measurableSet_closedBall
    (isCompact_closedBall 0 (D.outerRadius R)).measure_ne_top (fun _ _ h => h.1) ?_
  refine Eventually.of_forall fun v => ?_
  by_cases hv : D.q + (v:E) ∈ K
  · have hb := D.face_bound hR (y := D.q) (a := v) hv
    have hr := (norm_nonneg _).trans (hR _ D.high)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    refine iff_of_true ⟨?_,?_⟩ hv
    · exact closedBall_subset_closedBall (le_add_of_nonneg_right (norm_nonneg _)) hb
    · rw [infDist_zero_of_mem hv]
      exact mul_nonneg ht'.le (by positivity)
  · have hp := (hK.isClosed.notMem_iff_infDist_pos ⟨_,D.high⟩).mp hv
    have hh : Tendsto (fun t : ℝ => t * (2 * R + ‖D.axis‖)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
        (2 * R + ‖D.axis‖)
    filter_upwards [hh.eventually (gt_mem_nhds hp)] with t ht
    exact iff_of_false (fun h => (not_le.mpr ht) h.2) hv

/-- Almost no tangent coordinate is simultaneously on another low plane. -/
theorem ae_transverse (B : SweepDirection K) (hne : B.f ≠ D.f) :
    ∀ᵐ (v : D.f.ker) ∂D.tangentMeasure, B.f (D.p + (v:E)) ≠ B.f B.p := by
  let L : D.f.ker →ₗ[ℝ] ℝ := B.f.toLinearMap.comp D.f.ker.subtype
  have hk : L.ker ≠ ⊤ := by
    obtain ⟨v,hv⟩ := D.transverse B hne
    intro he
    exact hv (show L v = 0 from (congrArg (fun g : D.f.ker →ₗ[ℝ] ℝ => g v)
      (LinearMap.ker_eq_top.mp he)))
  rw [ae_iff]
  simp only [not_not]
  by_cases hw : ∃ w : D.f.ker, B.f (D.p + (w:E)) = B.f B.p
  · obtain ⟨w,hw⟩ := hw
    have hs : {v : D.f.ker | B.f (D.p + (v:E)) = B.f B.p} ⊆
        (fun v => v + -w) ⁻¹' (L.ker : Set D.f.ker) := by
      intro v hv
      change B.f (D.p + (v:E)) = B.f B.p at hv
      change B.f ((v:E) + -(w:E)) = 0
      rw [map_add,map_neg]
      rw [map_add] at hv hw
      linarith
    refine measure_mono_null hs ?_
    rw [measure_preimage_add_right,Measure.addHaar_submodule _ _ hk]
  · have h : {v : D.f.ker | B.f (D.p + (v:E)) = B.f B.p} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => hw ⟨_,h⟩
    rw [h,measure_empty]

theorem inner_limit [Fintype ι] (hK : IsCompact K) (H : ι → SweepDirection K) (i : ι)
    (hd : ∀ j, j ≠ i → (H j).f ≠ D.f) :
    Tendsto (fun t => D.tangentMeasure.real (D.innerBase H i t)) (𝓝[>] (0:ℝ))
      (𝓝 (D.tangentMeasure.real (D.faceBase D.p))) := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  refine limit_of_bounded_sets (fun t => (D.inner_compact hK H i t).measurableSet)
    (D.face_closed hK.isClosed D.p).measurableSet measurableSet_closedBall
    (isCompact_closedBall 0 (R+‖D.p‖)).measure_ne_top
    (fun _ _ h => D.face_bound hR (y := D.p) h.1) ?_
  have hfull : ∀ᵐ (v : D.f.ker) ∂D.tangentMeasure, ∀ j, j ≠ i → (H j).f (D.p + (v:E)) ≠ (H j).f (H j).p :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => D.ae_transverse (H j) (hd j hj)
  filter_upwards [hfull] with v hv
  by_cases hf : D.p + (v:E) ∈ K
  · have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, j ≠ i →
        (H j).f (H j).p + 2*t ≤ (H j).f (D.p + (v:E)) := by
      rw [eventually_all]
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => (h hj).elim
      have hlt := ((H j).min _ hf).lt_of_ne (hv j hj).symm
      have he : ContinuousAt (fun t : ℝ => (H j).f (H j).p + 2*t) 0 := by fun_prop
      exact ((he.eventually_lt (continuousAt_const (y := (H j).f (D.p + (v:E))))
        (by simpa using hlt)).filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht.le
    exact hh.mono fun _ ht => iff_of_true ⟨hf,ht⟩ hf
  · exact Eventually.of_forall fun _ => iff_of_false (fun h => hf h.1) hf

end SweepDirection
end KiwiLean.R403
