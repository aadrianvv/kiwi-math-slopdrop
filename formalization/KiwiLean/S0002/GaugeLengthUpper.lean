import KiwiLean.S0002.GaugeMetric
import KiwiLean.S0002.ArclengthSpeed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The genuine physical norm is a normed real vector space on the same
additive group. A Euclidean Lipschitz curve has physical variation at most
the integral of its actual gauge speed. This is the upper direction needed
for the explicit negative trial curve and equality of the girth infima. -/
namespace KiwiLean.S0002.GaugeMetric
noncomputable section
open Real Set MeasureTheory
open scoped NNReal ENNReal Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[instance_reducible] def physicalNormedSpace (N : AddGroupNorm E) (hom : ∀ a : ℝ, ∀ x : E, N (a • x)= |a| * N x) :
    NormedSpace ℝ (Space N) where
  toModule := inferInstanceAs (Module ℝ E)
  norm_smul_le a x := by
    change N (a • toRound N x) ≤ ‖a‖ * N (toRound N x)
    rw [hom,Real.norm_eq_abs]

/-- The upper length estimate uses the actual finite-dimensional physical
space, transporting the curve by the literal continuous linear identity. -/
theorem physical_variation_le_integral (N : AddGroupNorm E) (hom : ∀ a : ℝ, ∀ x : E, N (a • x)= |a| * N x)
    {K : ℝ≥0} (up : ∀ x : E,N x≤K*‖x‖) {a b : ℝ} (hab : a≤b) {v : ℝ→E} {L : ℝ≥0}
    (hl : LipschitzOnWith L v (Icc a b)) :
    eVariationOn (toPhysical N ∘ v) (Icc a b) ≤ ENNReal.ofReal (∫ t in a..b,N (deriv v t)) := by
  let _ : NormedSpace ℝ (Space N) := physicalNormedSpace N hom
  let P : E →ₗ[ℝ] Space N := { toFun := toPhysical N, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let C : E →L[ℝ] Space N := P.mkContinuous K (fun x ↦ up x)
  have eqC : (C : E→Space N)=toPhysical N := rfl
  have lip : LipschitzWith K C := by
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    rw [eqC,physical_dist,dist_eq_norm]; exact up _
  have fin : FiniteDimensional ℝ (Space N) := FiniteDimensional.of_surjective P (fun z ↦ ⟨toRound N z,rfl⟩)
  let _ := fin
  have T := Arclength.variation_le_integral_speed hab (lip.comp_lipschitzOnWith hl)
  rw [eqC] at T
  have ae : deriv (toPhysical N ∘ v) =ᵐ[volume.restrict (Ioc a b)] fun t ↦ C (deriv v t) := by
    rw [←restrict_Ioo_eq_restrict_Ioc]
    change ∀ᵐ t ∂volume.restrict (Ioo a b), deriv (toPhysical N ∘ v) t=C (deriv v t)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hl.ae_differentiableWithinAt_of_mem (μ:=volume)] with t ht ht'
    have D := ((ht ⟨ht'.1.le,ht'.2.le⟩).differentiableAt (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt
    rw [←eqC,(C.hasFDerivAt.comp_hasDerivAt _ D).deriv]
  have ie : (∫ t in a..b,‖deriv (toPhysical N ∘ v) t‖)=(∫ t in a..b,N (deriv v t)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hab]
    filter_upwards [ae] with t ht
    rw [ht];rfl
  rwa [ie] at T

#print axioms physical_variation_le_integral
end
end KiwiLean.S0002.GaugeMetric
