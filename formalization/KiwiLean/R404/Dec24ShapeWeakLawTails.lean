import KiwiLean.R404.Dec24ShapeEnvelope
import KiwiLean.R404.Dec24ShapeActualLawTightness
/-! The two exact-size shape laws are genuinely tight: at the natural
scale the support is mass-one, and in a general compact positive volume
window the compact axial-disk family has cap v. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem actual_natural_shape_tail {Λ:ℝ} (t:CompactRadiusTail Λ 1 1):
  ∃C:ℝ,0≤C ∧ Tendsto (compactEnvelope C (shapeRate/4)) atTop (𝓝 0) ∧
   ∀ᶠ n:ℕ in atTop,∀p:Set.Icc (0:ℝ) 1, |((p:ℝ)-1/2)*(n:ℝ)^(36/91:ℝ)|≤Λ→
   ∀pos:0<fullVolumeMass p n,∀k:ℕ,
     exactShapeWeakLaw p n (shapeNaturalScale n) pos (shapeGood k)ᶜ≤compactEnvelope C (shapeRate/4) k:=by
  obtain ⟨C,c,tail⟩:=natural_radius_tail t
  refine ⟨C,c,compactEnvelope_tendsto _ (by have :=shapeRate_pos;linarith),?_⟩
  filter_upwards [tail,eventually_gt_atTop (0:ℕ)] with n T np p bias pos k
  by_cases small:k<2
  · rw [compactEnvelope,ite_eq_left small]
    exact ProbabilityMeasure.apply_le_one _ _
  · rw [compactEnvelope,ite_eq_right small]
    apply bound_by_source _ _ p n pos _ _ (exactShapeWeakLaw_bad_le_radius p np pos k)
    have kp : (1:ℝ)≤(k:ℝ)/2:=by
      have two:(2:ℝ)≤(k:ℝ):=by exact_mod_cast (not_lt.mp small)
      linarith
    rw [show -(shapeRate/4*(k:ℝ))= -(shapeRate/2*((k:ℝ)/2)) by ring]
    exact T p bias ((k:ℝ)/2) kp
theorem actual_compact_shape_tail {Λ u v:ℝ}(vp:0≤v)(t:CompactRadiusTail Λ u v):
  ∃C:ℝ,0≤C ∧ Tendsto (compactEnvelope C (shapeRate/2)) atTop (𝓝 0) ∧
   ∀ᶠ R:ℝ in atTop,∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| *R^(3/4:ℝ)≤Λ→
   ∀n:ℕ,u*R^volumeExponent≤n→(n:ℝ)≤v*R^volumeExponent→∀pos:0<fullVolumeMass p n,∀k:ℕ,
   exactShapeWeakLaw p n R pos (shapeCompact (Real.toNNReal v) k)ᶜ≤compactEnvelope C (shapeRate/2) k:=by
  obtain ⟨C,c,tail⟩:=t
  refine ⟨C,c,compactEnvelope_tendsto _ (by have :=shapeRate_pos;linarith),?_⟩
  filter_upwards [tail,eventually_gt_atTop (0:ℝ)] with R T rp p bias n lo hi pos k
  by_cases small:k<2
  · rw [compactEnvelope,ite_eq_left small]
    exact ProbabilityMeasure.apply_le_one _ _
  · rw [compactEnvelope,ite_eq_right small]
    have mass:Real.toNNReal (R^(-volumeExponent))*(n:ℝ≥0)≤Real.toNNReal v:=by
      change ((Real.toNNReal (R^(-volumeExponent))*(n:ℝ≥0):ℝ≥0):ℝ)≤(Real.toNNReal v:ℝ)
      rw [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ (Real.rpow_nonneg rp.le _),Real.coe_toNNReal _ vp,Real.rpow_neg rp.le,←div_eq_inv_mul]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos rp _)).mpr hi
    apply bound_by_source _ _ p n pos _ _ (exactShapeWeakLaw_bad_compact_le_radius p n rp pos k mass)
    exact T p bias n lo hi k (by exact_mod_cast (show 1≤k by omega))
#print axioms actual_natural_shape_tail
#print axioms actual_compact_shape_tail
end KiwiLean.R404.Triangular.Shape
