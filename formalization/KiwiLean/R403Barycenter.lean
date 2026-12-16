import KiwiLean.R403CutEquality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # R403 §6: the common center is the volume barycenter

Equal cut laws of K and its translate-reflection determine the shift
from their first moments. Any point whose reflection is outside the body
can then be separated, contradicting equality of the one-dimensional laws.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} {f : E →L[ℝ] ℝ}

def volumeBarycenter (K : Set E) : E :=
  (μ.real K)⁻¹ • ∫ x in K, x ∂μ

/-- Turn equality of parallel cutting masses into equality of the associated
one-dimensional laws on the original body. -/
theorem map_eq_of_cut_shift (hK : IsCompact K) {δ : ℝ}
    (hs : ∀ t : ℝ, μ.real (lowerCut K f t) = μ.real (lowerCut (-K) f (t+δ))) :
    (μ.restrict K).map f = (μ.restrict K).map (fun x => -f x - δ) := by
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  let g (x : E) := -f x - δ
  have hm : Measurable g := f.continuous.measurable.neg.sub measurable_const
  apply Measure.ext_of_Iic
  intro t
  have he : lowerCut (-K) f (t+δ) = -(K ∩ g ⁻¹' Iic t) := by
    ext x
    change (-x ∈ K ∧ f x ≤ t+δ) ↔ (-x ∈ K ∧ -f (-x) - δ ≤ t)
    rw [map_neg,neg_neg,sub_le_iff_le_add]
  have ht := hs t
  rw [he,Measure.real,Measure.real,Measure.measure_neg] at ht
  change (μ.restrict K).map f (Iic t) = (μ.restrict K).map g (Iic t)
  rw [Measure.map_apply f.continuous.measurable measurableSet_Iic,Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (f.continuous.measurable measurableSet_Iic),
    Measure.restrict_apply (hm measurableSet_Iic),inter_comm _ K,inter_comm _ K]
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top_of_subset inter_subset_left hK.measure_ne_top)
    (measure_ne_top_of_subset inter_subset_left hK.measure_ne_top)).mp ht

theorem shift_eq_barycenter (hK : IsCompact K) (hi : (interior K).Nonempty) {δ : ℝ}
    (hs : (μ.restrict K).map f = (μ.restrict K).map (fun x => -f x - δ)) :
    f (volumeBarycenter μ K) + f (volumeBarycenter μ K) = -δ := by
  let : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hp := body_volume_pos μ hi hK.measure_ne_top
  have hg : Measurable (fun x => -f x - δ) := f.continuous.measurable.neg.sub measurable_const
  have he : (∫ x in K, f x ∂μ) = ∫ x in K, -f x - δ ∂μ := by
    calc
      _ = ∫ y, y ∂(μ.restrict K).map f :=
        (integral_map f.continuous.measurable.aemeasurable
          measurable_id.aestronglyMeasurable).symm
      _ = ∫ y, y ∂(μ.restrict K).map (fun x => -f x - δ) := by rw [hs]
      _ = _ := integral_map hg.aemeasurable measurable_id.aestronglyMeasurable
  have hi' : IntegrableOn (fun x : E => x) K μ :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hf : IntegrableOn f K μ := f.continuous.continuousOn.integrableOn_compact hK
  rw [integral_sub (show Integrable (fun x => -f x) (μ.restrict K) from hf.neg) (integrable_const _),integral_neg,setIntegral_const,smul_eq_mul] at he
  rw [volumeBarycenter,map_smul,smul_eq_mul,← f.integral_comp_comm hi']
  field_simp
  linarith

/-- Every reflection of a point of K belongs to K, not just almost every one. -/
theorem reflection_mem_of_halfSum_eq (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty) (he : μ.real (halfSum K (-K)) = μ.real K)
    {x : E} (hx : x ∈ K) : volumeBarycenter μ K + volumeBarycenter μ K - x ∈ K := by
  by_contra hn
  obtain ⟨l,a,hl,ha⟩ := geometric_hahn_banach_closed_point hc hK.isClosed hn
  have hne : l ≠ 0 := by
    intro hz
    have := hl x hx
    simp [hz] at this ha
    exact ha.not_ge this.le
  have hneg : μ.real (-K) = μ.real K := by
    unfold Measure.real
    rw [Measure.measure_neg]
  obtain ⟨δ,hs⟩ := cut_shift_of_halfSum_eq μ hd hK hK.neg hc hc.neg hi hneg he hne
  have hmap := map_eq_of_cut_shift μ hK hs
  have hb := shift_eq_barycenter μ hK hi hmap
  let g := fun z : E => -l z - δ
  have hg : Continuous g := l.continuous.neg.sub continuous_const
  have hxg : x ∈ g ⁻¹' Ioi a := by
    rw [map_sub,map_add,hb] at ha
    change a < -l x - δ
    linarith
  have hpos : 0 < (μ.restrict K).map g (Ioi a) := by
    rw [Measure.map_apply hg.measurable measurableSet_Ioi,
      Measure.restrict_apply (hg.measurable measurableSet_Ioi)]
    have ho : IsOpen (g ⁻¹' Ioi a) := isOpen_Ioi.preimage hg
    exact ((ho.inter isOpen_interior).measure_pos μ
      (meets_body_interior hc hi ho hx hxg)).trans_le
        (measure_mono (inter_subset_inter_right _ interior_subset))
  have hz : (μ.restrict K).map l (Ioi a) = 0 := by
    rw [Measure.map_apply l.continuous.measurable measurableSet_Ioi,
      Measure.restrict_apply (l.continuous.measurable measurableSet_Ioi),
      show l ⁻¹' Ioi a ∩ K = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun z hz => (hl z hz.2).not_ge (le_of_lt hz.1)),measure_empty]
  rw [hmap] at hz
  exact hpos.ne' hz

/-- Equality in Brunn–Minkowski for a compact convex body and its opposite
forces central symmetry, with no imported equality criterion. -/
theorem centrallySymmetric_of_halfSum_eq (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (he : μ.real (halfSum K (-K)) = μ.real K) :
    CentrallySymmetric K := by
  by_cases hd : 0 < finrank ℝ E
  · refine ⟨volumeBarycenter μ K,fun x => ⟨reflection_mem_of_halfSum_eq μ hd hK hc hi he,?_⟩⟩
    intro hx
    simpa only [sub_sub_cancel] using reflection_mem_of_halfSum_eq μ hd hK hc hi he hx
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    exact ⟨0,fun x => by rw [Subsingleton.elim (0+0-x) x]⟩

/-- Only the upper first variation at zero is needed; no mixed-volume
formula or equality hypothesis is taken as input. -/
theorem centrallySymmetric_of_variation (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      μ.real ((1-t) • K + t • (-K)) ≤ μ.real K + ε*t) :
    CentrallySymmetric K := by
  by_cases hd : 0 < finrank ℝ E
  · exact centrallySymmetric_of_halfSum_eq μ hK hc hi (halfSum_eq_of_variation μ hd hK hc hi hv)
  · let _ : Subsingleton E := Module.finrank_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    exact ⟨0,fun x => by rw [Subsingleton.elim (0+0-x) x]⟩

end KiwiLean.R403
end

