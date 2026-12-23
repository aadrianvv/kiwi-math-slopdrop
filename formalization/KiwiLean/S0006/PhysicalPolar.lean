import KiwiLean.S0006.GaussianPolar
import KiwiLean.S0006.CrossoverDirectionLaw

/-! The exact angular and slope product law of the manuscript's actual
uniformly sampled body. The angular component is the same one as in the
Gaussian polar reconstruction. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

noncomputable def crossoverPhysLaw (I : Type*) [Fintype I] (α : ℝ) :
    Measure (ℝ × EuclideanSpace ℝ I) :=
  uniformIn (axisRadius ⁻¹' crossoverBodyShape α)

noncomputable def physicalSlopeLaw (I : Type*) [Fintype I] (α : ℝ) : Measure ℝ :=
  (crossoverPhysLaw I α).map sampleSlope

noncomputable def physicalSlopeColumns (I J : Type*) [Fintype I] [Fintype J] (α : ℝ) : Measure (J→ℝ) :=
  Measure.pi (fun _ : J => physicalSlopeLaw I α)

theorem crossover_angle_eq_gaussian (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    (crossoverPhysLaw I α).map (radialDirection ∘ Prod.snd) = gaussDirectionLaw I := by
  let f := gaussRadialDensity (Fintype.card I)
  let μ := (volume : Measure (EuclideanSpace ℝ I)).withDensity (f ∘ norm)
  have he : stdGaussian (EuclideanSpace ℝ I) = μ := stdGaussian_euclidean_density
  let _ : IsProbabilityMeasure μ := by rw [← he]; infer_instance
  let _ := crossoverVolume_prob (F:=EuclideanSpace ℝ I) α ha ha1
  unfold gaussDirectionLaw
  rw [he]
  exact axialUniform_direction_matches_density _ (crossoverBodyShape_measurable α) f (gaussRadialDensity_measurable _)

theorem crossover_sample_split (α : ℝ) (ha : 0<α) (ha1 : α<1) :
    (Measure.pi (fun _ : J => crossoverPhysLaw I α)).map
      (fun p => (fun i => radialDirection (p i).2,fun i => sampleSlope (p i))) =
      (gaussDirectionColumns I J).prod (physicalSlopeColumns I J α) := by
  let _ : IsProbabilityMeasure (crossoverPhysLaw I α) := crossoverVolume_prob α ha ha1
  have H := iid_split_law (ι:=J) (crossoverPhysLaw I α) (a:=radialDirection ∘ Prod.snd)
    (b:=sampleSlope) (radialDirection_measurable.comp measurable_snd)
    (by unfold sampleSlope; fun_prop) (crossover_actual_body_direction_independent α ha ha1)
  rw [crossover_angle_eq_gaussian α ha ha1] at H
  exact H

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossover_sample_split
