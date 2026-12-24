import KiwiLean.P4b.GaussianMixture
import KiwiLean.P4b.OrthantEnergy

/-! A linear-in-variance cost of perturbing a finite Gaussian grid. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι : Type*} [Fintype ι] {A B : ι → ι → ℝ} {μ ν : Measure (ι → ℝ)}

omit [Fintype ι] in
private lemma mix_zero_iff {a : ℝ} (ha : 0 < a) (b : ℝ) (x y : ι → ℝ) :
    combine a b (x,y) ≤ 0 ↔ x ≤ (-b/a) • y := by
  have he (i : ι) : a * ((-b / a) * y i) = -(b * y i) := by
    field_simp
  change (∀ i, a*x i + b*y i ≤ 0) ↔ ∀ i, x i ≤ (-b/a) * y i
  exact forall_congr' fun i ↦ by
    conv_rhs => rw [← mul_le_mul_iff_right₀ ha,he]
    constructor <;> intro hi <;> linarith

theorem Centered.mix_zero (h : Centered μ A) (g : Centered ν B) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Orthant (combine a b) (μ.prod ν) 0 = ∫ y, Orthant id μ ((-b/a) • y) ∂ν := by
  let := h.law.isProbabilityMeasure
  let := g.law.isProbabilityMeasure
  let S : Set ((ι → ℝ) × (ι → ℝ)) := {z | combine a b z ≤ 0}
  have hm : MeasurableSet S := (isClosed_le (combine a b).continuous continuous_const).measurableSet
  have hi : Integrable (S.indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ)) (μ.prod ν) :=
    (integrable_const (1:ℝ)).indicator hm
  rw [Orthant,← integral_indicator_one hm, integral_prod_symm _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change (∫ x, S.indicator (1 : (ι → ℝ) × (ι → ℝ) → ℝ) (x,y) ∂μ) =
    μ.real (Set.Iic ((-b/a) • y))
  rw [← integral_indicator_one (measurableSet_Iic (a := (-b/a) • y))]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change S.indicator _ (x,y) = (Set.Iic ((-b/a) • y)).indicator _ x
  simp only [Set.indicator,S,Set.mem_ofPred,Set.mem_Iic,mix_zero_iff ha,Pi.one_apply]

private lemma price_exp {p Q C ε : ℝ} (hp : 0 < p) (hQ : 0 ≤ Q)
    (he : 0 < ε) (he' : ε < 1 / 2)
    (hq : Q ≤ C * (4 * -log p)) :
    p * exp (Q * (-√ε / √(1-ε)) ^ 2 / 2) ≤ p ^ (1-4*C*ε) := by
  have h : 0 < 1-ε := by linarith
  rw [div_pow,neg_sq,sq_sqrt he.le,sq_sqrt h.le,rpow_def_of_pos hp]
  calc
    _ = exp (log p + Q * (ε / (1-ε)) / 2) := by rw [exp_add,exp_log hp]
    _ ≤ _ := exp_le_exp.mpr (by
      have hh : ε / (1-ε) ≤ 2*ε :=
        (div_le_iff₀ h).mpr (by nlinarith)
      linarith only [mul_le_mul_of_nonneg_left hh hQ,mul_le_mul_of_nonneg_right hq he.le])

theorem perturb_orthant (h : Centered μ A) (g : Centered ν B)
    (hd : ∀ i, A i i = 1) (hs : ∀ i j, 0 ≤ A i j) {C ε : ℝ}
    (hC : 0 < C) (hE : ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) →
      (∑ i, ∑ j, w i * w j * B i j) ≤ C * ∑ i, ∑ j, w i * w j * A i j)
    (he : 0 < ε) (he' : ε < 1/2) :
    Orthant (combine (√(1-ε)) (√ε)) (μ.prod ν) 0 ≤
      Orthant id μ 0 ^ (1-4*C*ε) := by
  let := h.law.isProbabilityMeasure
  let := g.law.isProbabilityMeasure
  obtain ⟨hp,w,hw,hgrad,hq⟩ := orthant_energy h.law h.mean h.covar hd hs
  have ha : 0 < √(1-ε) := sqrt_pos.2 (by linarith)
  rw [h.mix_zero g ha]
  let t := -√ε / √(1-ε)
  let Y := fun y : ι → ℝ ↦ ∑ i, w i * y i
  have hm := g.linear_mgf w t
  have hi : Integrable (fun y ↦ exp (t * Y y)) ν := mgf_pos_iff.mp
    (hm.symm ▸ exp_pos _)
  have hg (y : ι → ℝ) : Orthant id μ (t • y) ≤ Orthant id μ 0 * exp (t * Y y) := by
    refine (hgrad _).trans_eq ?_
    simp only [Y,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]
  have hv : 0 ≤ ∑ i, ∑ j, w i * w j * B i j := by
    have hl (i : ι) : MemLp (fun y ↦ w i * y i) 2 ν := (g.lp i).const_mul _
    have ht := variance_nonneg Y ν
    rw [← covariance_self (show AEMeasurable Y ν from
      (show Continuous Y by unfold Y; fun_prop).aemeasurable),show Y =
      fun y : ι → ℝ ↦ ∑ i, w i * y i from rfl,covariance_fun_sum_fun_sum hl hl] at ht
    simpa only [covariance_const_mul_left,covariance_const_mul_right,g.covar,mul_assoc,
      mul_left_comm] using ht
  calc
    _ ≤ ∫ y, Orthant id μ 0 * exp (t * Y y) ∂ν :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (hi.const_mul _) (Eventually.of_forall hg)
    _ = Orthant id μ 0 * exp ((∑ i, ∑ j, w i * w j * B i j) * t ^ 2 / 2) := by
      rw [integral_const_mul,← hm]
      rfl
    _ ≤ _ := price_exp hp hv he he' ((hE w hw).trans (mul_le_mul_of_nonneg_left hq hC.le))

#print axioms perturb_orthant
end
end KiwiLean.P4b.Gauss
