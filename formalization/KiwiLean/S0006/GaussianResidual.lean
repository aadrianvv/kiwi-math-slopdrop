import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The Gaussian projection step in the Schur-complement argument:
the squared residual against any fixed codimension-d subspace has the law
of a sum of squares of d independent standard Gaussians. -/
namespace KiwiLean.S0006
open MeasureTheory ProbabilityTheory Set WithLp
open scoped InnerProductSpace BigOperators
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem stdGaussian_projection (U : Submodule ℝ F) :
    (stdGaussian F).map U.orthogonalProjectionOnto = stdGaussian U := by
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = charFun (stdGaussian F) (t:F) := by
      rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
      simp only [U.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ = _ := by simp [charFun_stdGaussian]

/-- The classical chi-square law, defined through independent standard normals;
equality with the separately used gamma density is not assumed here. -/
noncomputable def gaussianSquareSum (d : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).map (fun x => ∑ i, (x i)^2)

theorem gaussian_norm_sq_distribution :
    (stdGaussian F).map (fun x : F => ‖x‖^2) = gaussianSquareSum (Module.finrank ℝ F) := by
  let e := (stdOrthonormalBasis ℝ F).repr
  have he : (stdGaussian F).map e = stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    stdGaussian_map e
  have h : (fun x : F => ‖x‖^2) = (fun x : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) => ‖x‖^2) ∘ e := by
    funext x; simp [e]
  rw [h,← Measure.map_map (by fun_prop) e.continuous.measurable,he,← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  unfold gaussianSquareSum
  congr 1
  funext x
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,sq_abs]

/-- If the other columns span S, the conditional residual of a fresh independent
standard Gaussian column is a chi-square variable of dimension dim(Sᗮ). -/
theorem gaussian_residual_sq_distribution (S : Submodule ℝ F) :
    (stdGaussian F).map (fun x => ‖x-S.starProjection x‖^2) =
      gaussianSquareSum (Module.finrank ℝ (Sᗮ : Submodule ℝ F)) := by
  let U : Submodule ℝ F := Sᗮ
  have hh (x : F) : x - S.starProjection x = (U.orthogonalProjectionOnto x : F) := by
    have H := S.starProjection_add_starProjection_orthogonal x
    change S.starProjection x + (U.orthogonalProjectionOnto x : F) = x at H
    exact sub_eq_of_eq_add (by simpa only [add_comm] using H.symm)
  have he : (fun x : F => ‖x - S.starProjection x‖^2) =
    (fun u : U => ‖u‖^2) ∘ U.orthogonalProjectionOnto := by
    funext x; simp only [Function.comp_apply,hh]; rfl
  rw [he,← Measure.map_map (by fun_prop) U.orthogonalProjectionOnto.continuous.measurable,
    stdGaussian_projection,gaussian_norm_sq_distribution]
end KiwiLean.S0006
#print axioms KiwiLean.S0006.gaussian_residual_sq_distribution
