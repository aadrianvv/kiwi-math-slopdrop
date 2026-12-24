import KiwiLean.R400.LambdaWordMonodromy
import KiwiLean.R400.WordTraceArithmetic
import KiwiLean.R400.GoldbergStripLift

set_option autoImplicit false

/-!
# The signed word conjugation in the actual two analytic charts

For the second case the chosen trace-ten representative is B²ABA.
The already checked literal matrix identity has a minus sign.
Here it is transported through the real fractional action, where
that sign disappears. Thus the B U chart change really converts
the inverse A³B shift into the second marked deck word, while
its target action is precisely z ↦ (z−1)/z.
-/

namespace KiwiLean.R400.TraceTenChartConjugation

open UpperHalfPlane
open scoped MatrixGroups
open Matrix.SpecialLinearGroup
open ThetaLambdaTransforms ThetaDeck LambdaFiniteSymmetries LambdaCompactReduction
open LambdaWordMonodromy GoldbergStripLift StripChart StripDeckPeriod
open IntervalReplay SampleD
noncomputable section

def positiveTraceTenWord : Word := [.A, .A, .A, .B]
def negativeTraceTenWord : Word := [.Binv, .Ainv, .Ainv, .Ainv]
def secondTraceTenWord : Word := [.B, .B, .A, .B, .A]

def chosenTraceTenWord (t : ℕ) : Word :=
  if t = 1 then positiveTraceTenWord else secondTraceTenWord

def uSL : SL(2, ℤ) := ⟨traceTenConjugator, by decide⟩
def uInvSL : SL(2, ℤ) := ⟨traceTenConjugatorInverse, by decide⟩

theorem uInvSL_eq_inverse : uInvSL = uSL⁻¹ :=
  eq_inv_of_mul_eq_one_right (Subtype.ext traceTenConjugator_mul_inverse)

theorem generatorBinv_eq_inverse : generatorSL .Binv = (generatorSL .B)⁻¹ :=
  eq_inv_of_mul_eq_one_right (generatorSL_mul_inverse .B)

theorem uSL_action (τ : ℍ) : (uSL • τ : ℍ) = ⟨T (S τ), T_upper (S_upper τ.im_pos)⟩ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (_ : ℂ) = T (S τ)
  unfold T S
  norm_num [uSL, traceTenConjugator]
  rw [add_div, div_self τ.ne_zero]
  ring

theorem lambda_uSL (τ : ℍ) : lambdaMap (uSL • τ) = targetRotate (lambdaMap τ) := by
  apply Subtype.ext
  rw [uSL_action]
  exact thetaLambda_U τ.im_pos

/-- The extra B conjugation is the fixed cyclic rotation used in (1). -/
def chartChange (t : ℕ) : SL(2, ℤ) :=
  if t = 1 then 1 else generatorSL .B * uSL

theorem lambda_chartChange (t : ℕ) (τ : ℍ) :
    lambdaMap (chartChange t • τ) = targetTemplate t (lambdaMap τ) := by
  by_cases ht : t = 1
  · simp [chartChange, targetTemplate, ht, one_smul]
  · rw [chartChange, ite_eq_right ht, mul_smul, lambda_generatorSL .B, lambda_uSL]
    simp [targetTemplate, ht]

theorem charted_templateMap (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (v : sourceStrip ell) :
    templateMap t h hc v = lambdaMap (chartChange t • stripHomeomorphUpper t h hc v) :=
  (lambda_chartChange t (stripHomeomorphUpper t h hc v)).symm

theorem positive_word_action (τ : ℍ) : (wordSL positiveTraceTenWord • τ : ℍ) =
    ⟨W τ, W_upper τ.im_pos⟩ := by
  unfold positiveTraceTenWord
  rw [wordSL_cons, wordSL_cons, wordSL_cons, wordSL_cons, wordSL_nil, mul_one,
    mul_smul, mul_smul, mul_smul, generatorB_eq, generatorA_eq, generatorA_eq, generatorA_eq]
  rfl

theorem traceTen_word_product_inverse :
    wordSL negativeTraceTenWord = (wordSL positiveTraceTenWord)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  apply Subtype.ext
  change (wordSL positiveTraceTenWord : IntMatrix) * (wordSL negativeTraceTenWord : IntMatrix) = 1
  rw [wordSL_coe, wordSL_coe]
  exact inverseMatrix_A3B.1

theorem negative_word_action (τ : ℍ) : (wordSL negativeTraceTenWord • τ : ℍ) =
    ⟨Winv τ, Winv_upper τ.im_pos⟩ := by
  have first : wordSL positiveTraceTenWord • (wordSL negativeTraceTenWord • τ) = τ := by
    rw [traceTen_word_product_inverse, smul_inv_smul]
  have second : wordSL positiveTraceTenWord • (⟨Winv τ, Winv_upper τ.im_pos⟩ : ℍ) = τ :=
    (positive_word_action _).trans (UpperHalfPlane.ext (W_Winv τ))
  exact (MulAction.injective (wordSL positiveTraceTenWord)) (first.trans second.symm)

theorem chartChange_conjugation_second :
    (generatorSL .B * uSL) * wordSL negativeTraceTenWord * (generatorSL .B * uSL)⁻¹ =
      -wordSL secondTraceTenWord := by
  rw [mul_inv_rev, ← uInvSL_eq_inverse, ← generatorBinv_eq_inverse]
  apply Subtype.ext
  change (Letter.B.generator * traceTenConjugator) * (wordSL negativeTraceTenWord : IntMatrix) *
      (traceTenConjugatorInverse * Letter.Binv.generator) = -(wordSL secondTraceTenWord : IntMatrix)
  rw [wordSL_coe, wordSL_coe]
  unfold negativeTraceTenWord secondTraceTenWord
  simpa only [mul_assoc] using traceTenConjugation_B2ABA

/-- Exact compatibility between the marked positive vertical lift
and the chart's shift, in both original trace-ten cases. -/
theorem chartChange_shift (t : ℕ) {ell : ℝ} (h : 0 ≤ ell) (hc : Real.cosh ell = 5)
    (v : sourceStrip ell) :
    chartChange t • stripHomeomorphUpper t h hc (shiftV ell v) =
      wordSL (chosenTraceTenWord t) • (chartChange t • stripHomeomorphUpper t h hc v) := by
  let τ := stripHomeomorphUpper t h hc v
  have hτ : (stripHomeomorphUpper t h hc (shiftV ell v) : ℂ) =
      if t = 1 then W τ else Winv τ := tauCurve_vertical t h hc v.2
  by_cases ht : t = 1
  · simp only [chartChange, chosenTraceTenWord, ite_eq_left ht, one_smul]
    change stripHomeomorphUpper t h hc (shiftV ell v) = wordSL positiveTraceTenWord • τ
    apply UpperHalfPlane.ext
    exact (hτ.trans (ite_eq_left ht)).trans (congrArg UpperHalfPlane.coe (positive_word_action τ)).symm
  · let c := generatorSL .B * uSL
    have invShift : stripHomeomorphUpper t h hc (shiftV ell v) = wordSL negativeTraceTenWord • τ := by
      apply UpperHalfPlane.ext
      exact (hτ.trans (ite_eq_right ht)).trans
        (congrArg UpperHalfPlane.coe (negative_word_action τ)).symm
    have conjugated : c * wordSL negativeTraceTenWord = -wordSL secondTraceTenWord * c := by
      have e := congrArg (fun q : SL(2, ℤ) => q * c) chartChange_conjugation_second
      simpa only [c, mul_assoc, inv_mul_cancel, mul_one] using e
    simp only [chartChange, chosenTraceTenWord, ht, ↓reduceIte]
    change c • stripHomeomorphUpper t h hc (shiftV ell v) = wordSL secondTraceTenWord • (c • τ)
    rw [invShift, ← mul_smul, conjugated, mul_smul, ModularGroup.SL_neg_smul]

end
end KiwiLean.R400.TraceTenChartConjugation
