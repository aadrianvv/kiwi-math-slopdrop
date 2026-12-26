import KiwiLean.R405.ActualChordalCoordinates
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Homeomorph.Lemmas

namespace KiwiLean.R405
open Set Filter Complex
open scoped OnePoint Topology
noncomputable section

/-- Both charts meet continuously at the true point at infinity. -/
theorem chordalRead_continuous : Continuous chordalRead := by
  apply (OnePoint.continuous_iff chordalRead).mpr
  constructor
  · rw [coclosedCompact_eq_cocompact]
    change Tendsto chordalFinite (cocompact ℂ) (𝓝 ((0:ℂ),(1:ℝ)))
    have T : Tendsto (fun z:ℂ=>z⁻¹) (cocompact ℂ) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [norm_inv,Pi.inv_def] using (tendsto_norm_cocompact_atTop (E:=ℂ)).inv_tendsto_atTop
    have H := (chordalReciprocal_continuous.continuousAt (x:=(0:ℂ))).tendsto.comp T
    have H0 : chordalReciprocal 0=((0:ℂ),(1:ℝ)) := by simp [chordalReciprocal]
    rw [H0] at H
    apply H.congr'
    filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℂ)).eventually_gt_atTop 0] with z hz
    have e : z≠0 := norm_ne_zero_iff.mp hz.ne'
    have h := chordal_inverse z⁻¹ (inv_ne_zero e)
    simpa [Function.comp_def] using h.symm
  · exact chordalFinite_continuous

/-- The actual Riemann sphere has a compact chordal realization carrying
the original topology, not a different topology introduced for the metric. -/
def ChordalSphere := Set.range chordalRead
def chordalHomeo : OnePoint ℂ ≃ₜ ChordalSphere :=
  (chordalRead_continuous.isClosedEmbedding chordalRead_injective).toIsEmbedding.toHomeomorph

instance : CompactSpace ChordalSphere := chordalHomeo.compactSpace

#print axioms chordalRead_continuous
#print axioms chordalHomeo
end
end KiwiLean.R405
