import KiwiLean.R412.CollapseDistance
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Order.IntermediateValue

/-!
# R412: the key diameter inequality for a collapsed target

A radial coordinate for the collapsed pseudometric is 1-Lipschitz
on the original host and constant outside the open ball. On a
connected interpolated label its image contains an interval. Removing
the complement of the ball loses at most one value of that interval,
so its length is paid by the Hausdorff length inside the ball. This
avoids any choice of a simple path after collapsing a cycle.
-/

set_option autoImplicit false
open MeasureTheory Measure Metric Set
open scoped ENNReal
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {Y : Type*} [MetricSpace Y] {z x y : Y} {R : ℝ}

theorem collapse_outside (hx : R ≤ dist x z) (hy : R ≤ dist y z) :
    collapse z R x y = 0 := by
  apply le_antisymm _ collapse_nonneg
  exact collapse_le (.inr ⟨x,y,hx,hy,by simp⟩)

theorem collapse_lip (z : Y) (R : ℝ) (u : Y) : LipschitzWith 1 (collapse z R u) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  have hxy := collapse_triangle z R u x y
  have hyx := collapse_triangle z R u y x
  rw [collapse_symm z R y x] at hyx
  exact abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add'.mpr hyx).trans collapse_le_dist,
    (sub_le_iff_le_add'.mpr hxy).trans collapse_le_dist⟩

theorem collapse_constant (z : Y) (R : ℝ) (u : Y) (T : Set Y) :
    (collapse z R u '' (T \ ball z R)).Subsingleton := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  have he := collapse_outside (le_of_not_gt (mt mem_ball.mpr ha.2))
    (le_of_not_gt (mt mem_ball.mpr hb.2))
  have ht := collapse_triangle z R u a b
  have hs := collapse_triangle z R u b a
  rw [collapse_symm z R b a] at hs
  linarith

variable [MeasurableSpace Y] [BorelSpace Y] {T : Set Y}

theorem scalar_length {f : Y → ℝ} (hf : LipschitzWith 1 f) (S : Set Y) :
    volume (f '' S) ≤ hausdorffMeasure 1 S := by
  simpa only [hausdorffMeasure_real,ENNReal.coe_one,ENNReal.one_rpow,one_mul] using
    hf.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) S

theorem collapse_length (z : Y) (R : ℝ) (hc : IsPreconnected T) (hx : x ∈ T) (hy : y ∈ T) :
    ENNReal.ofReal (collapse z R x y) ≤ hausdorffMeasure 1 (T ∩ ball z R) := by
  let f := collapse z R x
  have hf := collapse_lip z R x
  have he : Icc (f x) (f y) ⊆ f '' (T ∩ ball z R) ∪ f '' (T \ ball z R) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := hc.intermediate_value hx hy hf.continuous.continuousOn ht
    by_cases h : v ∈ ball z R
    · exact .inl ⟨v,⟨hv,h⟩,rfl⟩
    · exact .inr ⟨v,⟨hv,h⟩,rfl⟩
  have h := (measure_mono (μ := volume) he).trans (measure_union_le _ _)
  rw [Real.volume_Icc,show f x = 0 from collapse_self,sub_zero,
    (collapse_constant z R x T).measure_zero volume,add_zero] at h
  exact h.trans (scalar_length hf _)

theorem direct_length (hc : IsPreconnected T) (hx : x ∈ T) (hy : y ∈ T) :
    ENNReal.ofReal (dist x y) ≤ hausdorffMeasure 1 T := by
  have hf : LipschitzWith 1 (dist x) := lipschitzWith_iff_dist_le_mul.mpr fun a b => by
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm x a,dist_comm x b]
    exact abs_dist_sub_le a b x
  have h := (measure_mono (μ := volume)
    (hc.intermediate_value hx hy hf.continuous.continuousOn)).trans (scalar_length hf T)
  rwa [Real.volume_Icc,dist_self,sub_zero] at h

end KiwiLean.R412.Adaptive
