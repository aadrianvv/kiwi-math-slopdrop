import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Group.BallSphere

/-! The normalized angular law in standard Euclidean coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped Pointwise
open Metric
namespace Arrangement

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Direction (d : ℕ) := sphere (0 : Space d) 1

def area (d : ℕ) : Measure (Direction d) := (volume : Measure (Space d)).toSphere

def uniform (d : ℕ) : Measure (Direction d) := (area d univ)⁻¹ • area d

variable {d : ℕ}

instance area_full (d : ℕ) : Measure.IsOpenPosMeasure (area d) := by
  unfold area
  infer_instance

instance area_finite (d : ℕ) : IsFiniteMeasure (area d) := by
  unfold area
  infer_instance

instance uniform_full (d : ℕ) : Measure.IsOpenPosMeasure (uniform d) where
  open_pos U o h := by
    rw [uniform,Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (o.measure_ne_zero _ h)

instance uniform_prob (d : ℕ) [NeZero d] : IsProbabilityMeasure (uniform d) where
  measure_univ := by
    have H : area d univ ≠ 0 := by
      rw [area,Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)) (measure_ball_pos _ _ one_pos).ne'
    rw [uniform,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel H (measure_ne_top _ _)]

lemma cone_neg (s : Set (Direction d)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' ((fun x : Direction d => -x) ⁻¹' s)) =
      (fun x : Space d => -x) ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨-v,hv,rfl⟩,by simp⟩
  rintro ⟨r,hr,_,⟨v,hv,rfl⟩,h⟩
  refine ⟨r,hr,_,⟨-v,show - -v ∈ s by simpa,rfl⟩,?_⟩
  change r • (-v.val) = x
  change r • v.val = -x at h
  rw [smul_neg,h,neg_neg]

theorem uniform_neg (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (Direction d)) (uniform d) (uniform d) := by
  let R := MeasurableEquiv.neg (Direction d)
  refine ⟨R.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply R.measurable hs,uniform,Measure.smul_apply,Measure.smul_apply]
  congr 1
  unfold area
  rw [Measure.toSphere_apply' _ (R.measurable hs),Measure.toSphere_apply' _ hs]
  change _ * volume (Ioo (0:ℝ) 1 • (Subtype.val '' ((fun x : Direction d => -x) ⁻¹' s))) = _
  rw [cone_neg]
  congr 1
  have H (U : Set (Space d)) : volume ((fun x => -x) ⁻¹' U) = volume U := by
    simpa [abs_inv,abs_pow] using
      Measure.addHaar_preimage_smul volume (show (-1:ℝ) ≠ 0 by norm_num) U
  exact H _

end Arrangement
end KiwiLean.S0003
