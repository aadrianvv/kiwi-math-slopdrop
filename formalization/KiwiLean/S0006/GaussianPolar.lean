import KiwiLean.S0006.GaussianDensity
import KiwiLean.S0006.ChiSquareLaw
import KiwiLean.S0006.GaussianRightInvariant
import KiwiLean.S0006.RadialDensity
import KiwiLean.S0006.ProductCouplings

/-! Exact polar disintegration of an iid standard Gaussian matrix: its
column directions form the actual normalized Gaussian direction law and
its squared radii are independent chi-squares. The reverse reconstruction
uses the same product law, not an assumed spherical distribution. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]

noncomputable def gaussDirectionLaw (I : Type*) [Fintype I] : Measure (EuclideanSpace ℝ I) :=
  (stdGaussian (EuclideanSpace ℝ I)).map radialDirection

noncomputable def gaussDirectionColumns (I J : Type*) [Fintype I] [Fintype J] :
    Measure (J → EuclideanSpace ℝ I) := Measure.pi (fun _ : J => gaussDirectionLaw I)

noncomputable def chiRadiusSqColumns (I J : Type*) [Fintype I] [Fintype J] : Measure (J → ℝ) :=
  Measure.pi (fun _ : J => chiSquaredLaw (Fintype.card I))

lemma gaussian_direction_independent_sqnorm :
    IndepFun (radialDirection : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
      (fun x => ‖x‖^2) (stdGaussian (EuclideanSpace ℝ I)) := by
  let f := gaussRadialDensity (Fintype.card I)
  let μ := (volume : Measure (EuclideanSpace ℝ I)).withDensity (f ∘ norm)
  have he : stdGaussian (EuclideanSpace ℝ I) = μ := stdGaussian_euclidean_density
  let _ : IsProbabilityMeasure μ := he ▸ inferInstanceAs (IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ I)))
  rw [he]
  have H := (radialDensity_indepFun (E:=EuclideanSpace ℝ I) f (gaussRadialDensity_measurable _)).comp
    (measurable_id (α:=EuclideanSpace ℝ I))
    (measurable_id.pow_const 2 : Measurable (fun x : ℝ => x^2))
  exact H

theorem stdGaussian_sqnorm_chi :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun x => ‖x‖^2) = chiSquaredLaw (Fintype.card I) := by
  rw [gaussian_norm_sq_distribution,finrank_euclideanSpace,gaussianSquareSum_eq_chiSquaredLaw Fintype.card_pos]

theorem gaussianColumns_polar :
    (gaussianColumns I J).map (fun w => (fun i => radialDirection (w i),fun i => ‖w i‖^2)) =
      (gaussDirectionColumns I J).prod (chiRadiusSqColumns I J) := by
  have H := iid_split_law (ι:=J) (stdGaussian (EuclideanSpace ℝ I))
    (a:=radialDirection) (b:=fun x => ‖x‖^2) radialDirection_measurable (by fun_prop)
      gaussian_direction_independent_sqnorm
  rw [stdGaussian_sqnorm_chi] at H
  exact H

noncomputable def rebuildGauss (z : (J → EuclideanSpace ℝ I) × (J → ℝ)) : J → EuclideanSpace ℝ I :=
  fun i => Real.sqrt (z.2 i) • z.1 i

lemma rebuildGauss_measurable : Measurable (rebuildGauss (I:=I) (J:=J)) := by
  unfold rebuildGauss
  fun_prop

theorem gaussianColumns_reconstruction :
    ((gaussDirectionColumns I J).prod (chiRadiusSqColumns I J)).map rebuildGauss =
      gaussianColumns I J := by
  rw [← gaussianColumns_polar,Measure.map_map rebuildGauss_measurable
    (show Measurable (fun w : J → EuclideanSpace ℝ I =>
      (fun i => radialDirection (w i),fun i => ‖w i‖^2)) from
      (Measurable.of_eval fun i => radialDirection_measurable.comp (measurable_pi_apply i)).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply i).norm.pow_const 2))]
  convert (Measure.map_id (μ:=gaussianColumns I J)) using 1
  apply congrArg (fun F : (J → EuclideanSpace ℝ I) → (J → EuclideanSpace ℝ I) => (gaussianColumns I J).map F)
  funext w i
  change Real.sqrt (‖w i‖^2) • (‖w i‖⁻¹:ℝ) • w i = w i
  rw [Real.sqrt_sq (norm_nonneg _),smul_smul]
  by_cases hx : w i=0
  · simp [hx]
  · simp [norm_ne_zero_iff.mpr hx]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.gaussianColumns_reconstruction

#print axioms KiwiLean.S0006.stdGaussian_euclidean_density
