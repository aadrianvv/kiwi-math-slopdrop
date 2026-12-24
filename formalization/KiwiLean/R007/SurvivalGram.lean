import KiwiLean.P4a.ScalarConcentration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic
/-! An upper bound for genuine survival in terms of just the sum of the
observation vectors. No independence, mixing theorem, bivariate Gaussian
quadrant formula, or assumption on the conditioned law is needed.
If A is contained in the negative orthant, then every coordinate on A is
either below -ε or falls in a marginal band of mass at most ε. Summing
those inequalities before Cauchy--Schwarz is essential. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem coordinate_bias {A : Set Ω} (mA : MeasurableSet A) (X : Lp ℝ 2 P)
    (std : HasLaw ⇑X (gaussianReal 0 1) P) (surv : ∀ w ∈ A, X w ≤ 0)
    {ε : ℝ} (he : 0 < ε) :
    ⟪indicatorConstLp 2 mA (measure_ne_top P _) (1:ℝ),X⟫ ≤ -ε*(P.real A-ε) := by
  let B := X ⁻¹' Icc (-ε) 0
  have mB : MeasurableSet B := (Lp.stronglyMeasurable X).measurable measurableSet_Icc
  have pb : P.real B ≤ ε := (std.measureReal_eq (p := (· ∈ Icc (-ε) 0)) measurableSet_Icc).trans_le
    (by change (gaussianReal 0 1).real (Icc (-ε) 0) ≤ ε; simpa only [zero_sub,neg_neg] using standard_interval (neg_nonpos.mpr he.le))
  have bnd : ∀ᵐ w ∂P.restrict A, X w ≤ -ε + B.indicator (fun _ => ε) w := by
    filter_upwards [ae_restrict_mem mA] with w hw
    by_cases h : w ∈ B
    · simpa only [indicator_of_mem h,neg_add_cancel] using surv w hw
    · have h' : X w < -ε := lt_of_not_ge (fun q => h ⟨q,surv w hw⟩)
      simpa only [indicator_of_notMem h,add_zero] using h'.le
  have bint : IntegrableOn (B.indicator (fun _ => ε)) A P := ((integrable_const ε).indicator mB).integrableOn
  have H := integral_mono_ae ((Lp.memLp X).integrable (by norm_num)).integrableOn
    ((integrable_const (-ε)).add bint) bnd
  change (∫ w in A, X w ∂P) ≤ (∫ w in A, -ε + B.indicator (fun _ => ε) w ∂P) at H
  rw [L2.inner_indicatorConstLp_one]
  rw [integral_add (integrable_const _) bint,setIntegral_const,setIntegral_indicator mB,setIntegral_const,
    smul_eq_mul,smul_eq_mul] at H
  have p := (measureReal_mono (inter_subset_right (s:=A) (t:=B))).trans pb
  nlinarith only [H,mul_le_mul_of_nonneg_right p he.le]

theorem survival_gram_bound {n : ℕ} (X : Fin n → Lp ℝ 2 P) {A : Set Ω}
    (mA : MeasurableSet A) (law : ∀ i, HasLaw ⇑(X i) (gaussianReal 0 1) P)
    (all : ∀ i w, w ∈ A → X i w ≤ 0) {ε : ℝ} (he : 0 < ε) :
    n*ε*(P.real A-ε) ≤ ‖∑ i, X i‖ := by
  classical
  let a := indicatorConstLp 2 mA (measure_ne_top P _) (1:ℝ)
  have h : ⟪a,∑ i, X i⟫ ≤ ∑ _ : Fin n, -ε*(P.real A-ε) := by
    rw [inner_sum]
    exact Finset.sum_le_sum (fun i _ => coordinate_bias mA _ (law i) (all i) he)
  have na : ‖a‖ ≤ 1 := by
    have H := L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (μ:=P) mA mA
    change ⟪a,a⟫ = _ at H
    rw [real_inner_self_eq_norm_sq,inter_self] at H
    have p : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq (by simp)
    nlinarith only [H,p,norm_nonneg a]
  have low := (abs_real_inner_le_norm a (∑ i, X i)).trans
    (mul_le_of_le_one_left (norm_nonneg _) na)
  have lb := (abs_le.mp low).1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  nlinarith only [h,lb]
#print axioms survival_gram_bound
end KiwiLean.R007.Gaussian
