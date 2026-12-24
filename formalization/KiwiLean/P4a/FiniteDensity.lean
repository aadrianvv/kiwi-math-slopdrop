import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! The density calculation from P5d.GaussianDensity, generalized to any finite
index type so projections can retain the original coordinate names. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped NNReal ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι]

def base (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure (base ι) := by unfold base; infer_instance

def law [DecidableEq ι] (S : Matrix ι ι ℝ) :=
  (multivariateGaussian 0 S).map (EuclideanSpace.equiv ι ℝ)

instance [DecidableEq ι] (S : Matrix ι ι ℝ) : IsProbabilityMeasure (law S) := by
  unfold law
  infer_instance

theorem standard_joint :
    base ι =
      volume.withDensity (fun x : (ι → ℝ) ↦
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold base
  apply Measure.pi_eq
  intro s hs
  have hi : Integrable (fun x : (ι → ℝ) ↦ ∏ i, gaussianPDFReal 0 1 (x i))
      (Measure.pi (fun i ↦ volume.restrict (s i))) :=
    Integrable.fintype_prod (f := fun _ ↦ gaussianPDFReal 0 1)
      (fun _ ↦ (integrable_gaussianPDFReal _ _).restrict)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun _ ↦ prod_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _))),
    integral_fintype_prod_eq_prod (fun _ : ι ↦ gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  exact prod_congr rfl fun _ _ ↦ (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm

theorem standard_kernel (x : (ι → ℝ)) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
      (√(2*π))⁻¹ ^ Fintype.card ι * exp (-(x ⬝ᵥ x)/2) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,prod_const,
    card_univ,← Real.exp_sum,← sum_div,sum_neg_distrib,sq,dotProduct]

variable [DecidableEq ι] {S : Matrix ι ι ℝ}

theorem law_as_map (S : Matrix ι ι ℝ) :
    law S =
      (base ι).map (toLin' (CFC.sqrt S)) := by
  unfold base law
  rw [multivariateGaussian,← map_pi_eq_stdGaussian,Measure.map_map
    (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop) (by fun_prop)]
  refine congrArg (Measure.map · _) ?_
  funext x
  simp only [Function.comp_apply,zero_add]
  rfl

theorem root_energy (hs : S.PosDef) (x : (ι → ℝ)) :
    (CFC.sqrt S *ᵥ x) ⬝ᵥ S⁻¹ *ᵥ (CFC.sqrt S *ᵥ x) = x ⬝ᵥ x := by
  let A := CFC.sqrt S
  have ha : A*A = S := CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg
  have ht : Aᵀ = A := isHermitian_iff_isSymm.mp
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hu : IsUnit A.det := by
    have hh := hs.det_pos
    rw [← ha,det_mul] at hh
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hh.ne')
  have he : Aᵀ * (S⁻¹*A) = 1 := by
    rw [ht,← ha,Matrix.mul_inv_rev,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_one,Matrix.mul_nonsing_inv _ hu]
  change A *ᵥ x ⬝ᵥ S⁻¹ *ᵥ (A *ᵥ x) = _
  rw [← vecMul_transpose A x,← dotProduct_mulVec]
  rw [vecMul_transpose A x,mulVec_mulVec x S⁻¹ A,mulVec_mulVec,he,one_mulVec]

def gaussianWeight (S : Matrix ι ι ℝ) (x : (ι → ℝ)) :=
  (√(2*π))⁻¹ ^ Fintype.card ι * exp (-(log S.det + x ⬝ᵥ S⁻¹ *ᵥ x)/2)

theorem law_density (hs : S.PosDef) {Z : Set ((ι → ℝ))} (hz : MeasurableSet Z) :
    law S Z = ∫⁻ x in Z, ENNReal.ofReal (gaussianWeight S x) := by
  let A := CFC.sqrt S
  have ha : A*A = S := CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg
  have hdet : A.det * A.det = S.det := (det_mul _ _).symm.trans (congrArg Matrix.det ha)
  have hn : A.det ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne hdet hs.det_pos.ne')
  have hl : |A.det⁻¹| = exp (-(log S.det)/2) := by
    rw [← hdet,log_mul hn hn,show -(log A.det + log A.det)/2 = -log A.det by ring,
      exp_neg,exp_log_eq_abs hn,abs_inv]
  let F (x : (ι → ℝ)) := ENNReal.ofReal ((√(2*π))⁻¹ ^ Fintype.card ι * exp (-(x ⬝ᵥ S⁻¹ *ᵥ x)/2))
  have hm : Measurable F := by
    have ht : Continuous (fun x : (ι → ℝ) ↦ x ⬝ᵥ S⁻¹ *ᵥ x) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact (continuous_const.mul (ht.neg.div_const _).rexp).measurable.ennreal_ofReal
  have hf : Measurable (toLin' A) := (toLin' A).continuous_of_finiteDimensional.measurable
  calc
    _ = ∫⁻ x in (toLin' A) ⁻¹' Z, F (toLin' A x) := by
      rw [law_as_map,Measure.map_apply hf hz,standard_joint,
        withDensity_apply _ (hz.preimage hf)]
      refine lintegral_congr (fun x ↦ ?_)
      rw [standard_kernel]
      unfold F A
      rw [toLin'_apply,root_energy hs]
    _ = ∫⁻ x in Z, F x ∂volume.map (toLin' A) := (setLIntegral_map hz hm hf).symm
    _ = _ := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hn,setLIntegral_smul_measure,
        smul_eq_mul,← lintegral_const_mul _ hm]
      refine lintegral_congr (fun x ↦ ?_)
      unfold F gaussianWeight
      rw [← ENNReal.ofReal_mul (abs_nonneg _),hl,neg_add,add_div,exp_add,mul_left_comm]

#print axioms law_density
end
end KiwiLean.P4a.Finite
