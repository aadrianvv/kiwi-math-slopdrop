import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Any finite centered Gaussian vector is the linear image of independent
normals, with the rows of the map having the prescribed Gram matrix. -/
namespace KiwiLean.P4b.Gauss
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → (ι → ℝ)} {A : ι → ι → ℝ}

abbrev normal (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι ↦ gaussianReal 0 1

def applyRows (M : ι → ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) := by
  classical
  exact (Matrix.toLin' (Matrix.of M)).toContinuousLinearMap

lemma rows_apply (M : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    applyRows M x i = ∑ j, M i j * x j := rfl

theorem gaussian_factor (hX : HasGaussianLaw X μ) (hc : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hA : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; μ] = A i j) :
    ∃ M : ι → ι → ℝ, (∀ i j, (∑ k, M i k * M j k) = A i j) ∧
      μ.map X = (normal ι).map (applyRows M) := by
  classical
  let := hX.isProbabilityMeasure
  let e := EuclideanSpace.equiv ι ℝ
  let Y := fun ω ↦ e.symm (X ω)
  have hY : HasGaussianLaw Y μ := hX.map_equiv_fun e.symm
  have hm (i : ι) : MemLp (fun ω ↦ X ω i) 2 μ :=
    (hX.map_fun (.proj i)).memLp_two
  let B := Matrix.of A
  have hcov (x y : EuclideanSpace ℝ ι) :
      covarianceBilin (μ.map Y) x y = x ⬝ᵥ B *ᵥ y := by
    have ht := covarianceBilin_apply_pi (X := fun i ω ↦ X ω i) hm x y
    refine ht.trans ?_
    simp only [B,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum,hA]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp : B.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact isHermitian_iff_isSymm.mpr (by
        ext i j
        change A j i = A i j
        rw [← hA,← hA,covariance_comm])
    intro x
    have hs := covarianceBilin_self_nonneg (μ := μ.map Y) (toLp 2 x)
    rw [hcov] at hs
    simpa only [star_trivial] using hs
  have hmean : ∫ ω, X ω ∂μ = 0 := by
    ext i
    rw [eval_integral (fun i ↦ (hm i).integrable (by norm_num))]
    exact hc i
  have hlaw : μ.map Y = multivariateGaussian 0 B := by
    let := hY.isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map hY.aemeasurable (by fun_prop),integral_id_multivariateGaussian']
      change ∫ ω, e.symm.toContinuousLinearMap (X ω) ∂μ = 0
      rw [ContinuousLinearMap.integral_comp_comm _ hX.integrable,hmean,map_zero]
    ext x y
    rw [hcov,covarianceBilin_multivariateGaussian hp]
  let M := CFC.sqrt B
  have hM : M * M = B := CFC.sqrt_mul_sqrt_self B hp.nonneg
  have htr : Mᵀ = M := isHermitian_iff_isSymm.mp
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  refine ⟨M,?_,?_⟩
  · intro i j
    change (M * Mᵀ) i j = B i j
    rw [htr,hM]
  calc
    μ.map X = (μ.map Y).map e := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
      simp [Function.comp_def,Y]
    _ = _ := by
      rw [hlaw,multivariateGaussian,← map_pi_eq_stdGaussian,Measure.map_map
        (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
      refine congrArg (Measure.map · _) ?_
      funext x
      simp only [Function.comp_apply,zero_add]
      rfl

#print axioms gaussian_factor
end
end KiwiLean.P4b.Gauss
