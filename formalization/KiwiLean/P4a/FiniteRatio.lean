import KiwiLean.P4a.FiniteDensity

/-! Exact likelihood ratio relative to independent standard coordinates. -/
namespace KiwiLean.P4a.Finite
open MeasureTheory ProbabilityTheory Matrix Finset Real
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator
noncomputable section

variable {ι : Type} [Fintype ι]

def normal (x : ι → ℝ) :=
  (√(2*π))⁻¹ ^ Fintype.card ι * exp (-(x ⬝ᵥ x)/2)

theorem base_density :
    base ι = volume.withDensity (fun x : ι → ℝ ↦ ENNReal.ofReal (normal x)) := by
  rw [standard_joint]
  simp_rw [standard_kernel]
  rfl

theorem normal_measurable : Measurable (fun x : ι → ℝ ↦ ENNReal.ofReal (normal x)) :=
  (continuous_const.mul
    ((continuous_id.dotProduct continuous_id).neg.div_const _).rexp).measurable.ennreal_ofReal

variable [DecidableEq ι] {S : Matrix ι ι ℝ}

def ratio (S : Matrix ι ι ℝ) (x : ι → ℝ) :=
  exp ((x ⬝ᵥ x - x ⬝ᵥ S⁻¹ *ᵥ x - log S.det)/2)

def likelihood (S : Matrix ι ι ℝ) (x : ι → ℝ) := ENNReal.ofReal (ratio S x)

theorem ratio_continuous (S : Matrix ι ι ℝ) : Continuous (ratio S) :=
  (((continuous_id.dotProduct continuous_id).sub
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))).sub
      continuous_const |>.div_const _).rexp

theorem likelihood_measurable (S : Matrix ι ι ℝ) : Measurable (likelihood S) :=
  (ratio_continuous S).measurable.ennreal_ofReal

theorem likelihood_pos (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 < likelihood S x :=
  ENNReal.ofReal_pos.mpr (exp_pos _)

theorem normal_mul_ratio (S : Matrix ι ι ℝ) (x : ι → ℝ) :
    normal x * ratio S x = gaussianWeight S x := by
  rw [normal,ratio,gaussianWeight,mul_assoc,← exp_add]
  congr 2
  ring

theorem law_withDensity (hs : S.PosDef) :
    law S = (base ι).withDensity (likelihood S) := by
  rw [base_density,← withDensity_mul _ normal_measurable (likelihood_measurable S)]
  ext1 Z hZ
  rw [law_density hs hZ,withDensity_apply _ hZ]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.mul_apply,likelihood,← ENNReal.ofReal_mul (show 0 ≤ normal x by
    unfold normal; positivity),normal_mul_ratio]

theorem root_square (hs : S.PosDef) (x : ι → ℝ) :
    (CFC.sqrt S *ᵥ x) ⬝ᵥ (CFC.sqrt S *ᵥ x) = x ⬝ᵥ S *ᵥ x := by
  have ht : (CFC.sqrt S)ᵀ = CFC.sqrt S := isHermitian_iff_isSymm.mp
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  rw [← vecMul_transpose (CFC.sqrt S) x,← dotProduct_mulVec,
    vecMul_transpose,mulVec_mulVec,ht,CFC.sqrt_mul_sqrt_self S hs.posSemidef.nonneg]

#print axioms law_withDensity
#print axioms root_square
end
end KiwiLean.P4a.Finite
