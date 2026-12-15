import KiwiLean.R400.FixedSchifferFourierModes
import KiwiLean.R400.FixedSchifferSmallSourceChange
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial synthesis of the actual small Beltrami solution

The zero mode contributes an affine conjugate term. Each nonzero
mode is divided by its conjugate-linear symbol, so its derivative
coefficients become a and m a. The unweighted ℓ¹ bound already
gives uniform summability of both real derivatives. Evaluating the
solved coefficient equation then gives the actual Beltrami equation,
and the small global correction has Lipschitz constant <1.
-/

namespace KiwiLean.R400.FixedSchifferFourierSolve

open Complex Set Metric Function
open scoped Topology NNReal lp ComplexConjugate
open FixedSchifferFourierNeumann FixedSchifferFourierCharacters FixedSchifferFourierModes
open FixedSchifferWirtinger FixedSchifferStraighteningControl FixedSchifferSmallSourceChange
noncomputable section

def seriesValue (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) : ℂ :=
  evaluate (characterAt d z) a

private theorem series_norm_le (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) :
    ‖seriesValue d a z‖≤‖a‖ :=
  (lp.norm_tsum_le (coefficientMultiplier (characterAt d z).value
    (fun i => ((characterAt d z).unit i).le) a)).trans (multiplier_norm_le _ _ a)

def primitiveCoeff (d : ℝ) (a : Coefficients ModeIndex) (n : ModeIndex) : ℂ :=
  if n=0 then 0 else a n/symbolBar d n

def modePrimitive (d : ℝ) (a : Coefficients ModeIndex) (n : ModeIndex) (z : ℂ) : ℂ :=
  primitiveCoeff d a n*mode d n z

def primitive (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) : ℂ :=
  ∑' n, modePrimitive d a n z

def correction (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) : ℂ :=
  a 0*conj z+primitive d a z-primitive d a 0

@[simp] theorem correction_zero (d : ℝ) (a : Coefficients ModeIndex) :
    correction d a 0=0 := by simp [correction]

private theorem symbolBar_ne_zero {d : ℝ} (dp : 0<d) {n : ModeIndex} (nn : n≠0) :
    symbolBar d n≠0 := norm_pos_iff.mp ((by positivity : 0<d/2).trans_le (symbolBar_lower dp nn))

private theorem primitive_coeff_bound {d : ℝ} (dp : 0<d) (a : Coefficients ModeIndex) (n : ModeIndex) :
    ‖primitiveCoeff d a n‖≤‖a n‖/(d/2) := by
  by_cases zero : n=0
  · simp only [primitiveCoeff,ite_eq_left zero,norm_zero]
    exact div_nonneg (norm_nonneg _) (by positivity)
  · rw [primitiveCoeff,ite_eq_right zero,norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (symbolBar_lower dp zero)

def termD (d : ℝ) (a : Coefficients ModeIndex) (n : ModeIndex) (z : ℂ) : ℂ→L[ℝ]ℂ :=
  fromWirtinger (mode d n z*(modeMultiplier d n*a n))
    (if n=0 then 0 else mode d n z*a n)

private theorem term_deriv {d : ℝ} (dp : 0<d) (a : Coefficients ModeIndex) (n : ModeIndex) (z : ℂ) :
    HasFDerivAt (modePrimitive d a n) (termD d a n z) z := by
  apply ((mode_deriv d n z).const_mul (primitiveCoeff d a n)).congr_fderiv
  unfold termD
  have hZ : primitiveCoeff d a n*(mode d n z*symbolZ d n) =
      mode d n z*(modeMultiplier d n*a n) := by
    by_cases e : n=0
    · simp [primitiveCoeff,modeMultiplier,e]
    · rw [primitiveCoeff,modeMultiplier,ite_eq_right e,ite_eq_right e]
      ring
  have hB : primitiveCoeff d a n*(mode d n z*symbolBar d n) =
      if n=0 then 0 else mode d n z*a n := by
    by_cases e : n=0
    · simp [primitiveCoeff,e]
    · rw [primitiveCoeff,ite_eq_right e,ite_eq_right e]
      field_simp [symbolBar_ne_zero dp e]
  apply ContinuousLinearMap.ext
  intro u
  simp only [smul_apply,smul_eq_mul,fromWirtinger_apply,mul_add,← mul_assoc,hZ,hB]

private theorem term_bound (d : ℝ) (a : Coefficients ModeIndex) (n : ModeIndex) (z : ℂ) :
    ‖termD d a n z‖≤2*‖a n‖ := by
  have za : ‖mode d n z*(modeMultiplier d n*a n)‖≤‖a n‖ := by
    simpa only [norm_mul,norm_mode,one_mul] using
      mul_le_of_le_one_left (norm_nonneg (a n)) (modeMultiplier_norm d n)
  have ba : ‖if n=0 then 0 else mode d n z*a n‖≤‖a n‖ := by
    split
    · exact norm_zero.trans_le (norm_nonneg _)
    · simp
  exact (fromWirtinger_norm_le _ _).trans ((add_le_add za ba).trans_eq (by ring))

private theorem primitive_hasFDerivAt {d : ℝ} (dp : 0<d) (a : Coefficients ModeIndex) (z : ℂ) :
    HasFDerivAt (primitive d a) (∑' n, termD d a n z) z := by
  have edge : Summable (fun n => modePrimitive d a n 0) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      simpa only [modePrimitive,norm_mul,norm_mode,mul_one] using primitive_coeff_bound dp a n)
      ((summable_coefficient_norm a).div_const _)
  exact hasFDerivAt_tsum ((summable_coefficient_norm a).mul_left 2)
    (term_deriv dp a) (term_bound d a) edge z

private theorem termD_summable (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) :
    Summable (fun n => termD d a n z) :=
  (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => term_bound d a n z)
    ((summable_coefficient_norm a).mul_left 2)).of_norm

private theorem mode_zero_add (d : ℝ) (a : Coefficients ModeIndex) (z : ℂ) :
    a 0+(∑' n : ModeIndex, if n=0 then 0 else mode d n z*a n)=seriesValue d a z := by
  let f : ModeIndex→ℂ := fun n => mode d n z*a n
  have summableF : Summable f := coefficient_evaluation_summable (characterAt d z) a
  have normF : Summable (fun n => ‖f n‖) := by
    simpa only [f,norm_mul,norm_mode,one_mul] using summable_coefficient_norm a
  have remove : Summable (fun n : ModeIndex => if n=0 then 0 else f n) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) normF
    split
    · simp
    · rfl
  have delta : HasSum (fun n : ModeIndex => if n=0 then a 0 else 0) (a 0) := hasSum_ite_eq 0 (a 0)
  change a 0+(∑' n : ModeIndex, if n=0 then 0 else f n)=∑' n, f n
  rw [← delta.tsum_eq,← delta.summable.tsum_add remove]
  apply tsum_congr
  intro n
  by_cases eq : n=0
  · subst n
    simp [f,mode_zero]
  · simp [eq]

theorem correction_hasFDerivAt {d : ℝ} (dp : 0<d) (a : Coefficients ModeIndex) (z : ℂ) :
    HasFDerivAt (correction d a)
      (fromWirtinger (seriesValue d (coefficientMultiplier (modeMultiplier d)
        (modeMultiplier_norm d) a) z) (seriesValue d a z)) z := by
  let D := fromWirtinger 0 (a 0)+(∑' n,termD d a n z)
  have first : HasFDerivAt (fun u : ℂ => a 0*conj u) (fromWirtinger 0 (a 0)) z := by
    have eq (b : ℂ) : fromWirtinger 0 b=b • (conjCLE : ℂ→L[ℝ]ℂ) := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [fromWirtinger_apply,zero_mul,zero_add,smul_apply,smul_eq_mul]
      rfl
    exact ((conjCLE : ℂ→L[ℝ]ℂ).hasFDerivAt.const_mul (a 0)).congr_fderiv (eq (a 0)).symm
  have hf : HasFDerivAt (correction d a) D z :=
    (first.add (primitive_hasFDerivAt dp a z)).sub_const _
  have HZ : wirtinger D =
      seriesValue d (coefficientMultiplier (modeMultiplier d) (modeMultiplier_norm d) a) z := by
    rw [← wirtingerCLM_apply D]
    change wirtingerCLM (fromWirtinger 0 (a 0)+(∑' n,termD d a n z)) = _
    rw [map_add,wirtingerCLM_apply,wirtinger_fromWirtinger,zero_add,
      wirtingerCLM.map_tsum (termD_summable d a z)]
    simp only [seriesValue,evaluate_apply,wirtingerCLM_apply,termD,wirtinger_fromWirtinger]
    rfl
  have HB : wirtingerBar D = seriesValue d a z := by
    rw [← wirtingerBarCLM_apply D]
    change wirtingerBarCLM (fromWirtinger 0 (a 0)+(∑' n,termD d a n z)) = _
    rw [map_add,wirtingerBarCLM_apply,wirtingerBar_fromWirtinger,
      wirtingerBarCLM.map_tsum (termD_summable d a z)]
    simpa only [wirtingerBarCLM_apply,termD,wirtingerBar_fromWirtinger] using mode_zero_add d a z
  rw [← HZ,← HB,fromWirtinger_eq]
  exact hf

theorem correction_lipschitz {d : ℝ} (dp : 0<d) (a : Coefficients ModeIndex) :
    LipschitzWith (2*‖a‖₊) (correction d a) := by
  apply lipschitzWith_of_nnnorm_fderiv_le (fun z => (correction_hasFDerivAt dp a z).differentiableAt)
  intro z
  rw [(correction_hasFDerivAt dp a z).fderiv]
  change ‖fromWirtinger _ _‖≤2*‖a‖
  refine (fromWirtinger_norm_le _ _).trans ?_
  have zBound := (series_norm_le d (coefficientMultiplier (modeMultiplier d)
    (modeMultiplier_norm d) a) z).trans (multiplier_norm_le _ _ a)
  have barBound := series_norm_le d a z
  linarith

/-- For genuinely small absolutely summable periodic data, build an
actual global source map solving the pointwise Beltrami equation.
The remaining input for the manuscript is the Fourier norm/reconstruction
of its explicit compactly supported raw coefficient. -/
theorem exists_small_periodic_beltrami_solution {d : ℝ} (dp : 0<d)
    (μ : Coefficients ModeIndex) (small : ‖μ‖<1/3) :
    ∃ (h : ℂ→ℂ) (k : ℝ≥0), k<1 ∧ (k:ℝ)≤2*‖μ‖/(1-‖μ‖) ∧ h 0=0 ∧
      LipschitzWith k h ∧ Differentiable ℝ h ∧
      ∀ z : ℂ, wirtingerBar (fderiv ℝ (bend h) z)=
        seriesValue d μ z * wirtinger (fderiv ℝ (bend h) z) := by
  let m := modeMultiplier d
  let mb := modeMultiplier_norm d
  have ltOne : ‖μ‖<1 := by linarith
  obtain ⟨a,solved,bound⟩ := exists_schiffer_beltrami_coefficients μ m mb ltOne
  let h := correction d a
  have half : ‖μ‖/(1-‖μ‖)<1/2 :=
    (div_lt_iff₀ (sub_pos.mpr ltOne)).2 (by linarith)
  have kSmall : (2*‖a‖₊:ℝ≥0)<1 := by
    change 2*‖a‖<1
    linarith [bound.trans_lt half]
  refine ⟨h,2*‖a‖₊,kSmall,?_,correction_zero d a,correction_lipschitz dp a,
    fun z => (correction_hasFDerivAt dp a z).differentiableAt,?_⟩
  · change 2*‖a‖≤2*‖μ‖/(1-‖μ‖)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left bound (by norm_num)
  · intro z
    let X := seriesValue d (coefficientMultiplier m mb a) z
    let Y := seriesValue d a z
    have diff : HasFDerivAt (bend h) (fromWirtinger (1+X) Y) z := by
      have idPlus := (hasFDerivAt_id z).add (correction_hasFDerivAt dp a z)
      change HasFDerivAt (bend h) ((ContinuousLinearMap.id ℝ ℂ)+fromWirtinger X Y) z at idPlus
      apply idPlus.congr_fderiv
      apply ContinuousLinearMap.ext
      intro u
      simp only [fromWirtinger_apply,add_apply,ContinuousLinearMap.id_apply]
      ring
    rw [diff.fderiv,wirtingerBar_fromWirtinger,wirtinger_fromWirtinger,mul_add,mul_one]
    have pt := congrArg (evaluate (characterAt d z)) solved
    rw [map_add,evaluate_convolution] at pt
    exact pt

end
end KiwiLean.R400.FixedSchifferFourierSolve
