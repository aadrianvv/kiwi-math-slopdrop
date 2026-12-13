import KiwiLean.P4b.SteinIntegral

/-! The finite-dimensional Gaussian integration by parts identity, in directions
of arbitrary continuous linear observables of one Gaussian random element. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory ProbabilityTheory Real
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsGaussian μ]
    (X : E →L[ℝ] (ι → ℝ)) (Y : StrongDual ℝ E)
    {f : (ι → ℝ) → ℝ} {g : ι → (ι → ℝ) → ℝ} {C : ℝ}

theorem stein (h : Smooth f g C) (hy : ∫ x, Y x ∂μ = 0) :
    (∫ x, Y x * f (X x) ∂μ) =
      ∑ i, cov[Y,fun x ↦ X x i; μ] * ∫ x, g i (X x) ∂μ := by
  have hw := rotated_average μ X Y h hy
  have hyl : MemLp Y 2 μ := IsGaussian.memLp_dual μ Y _ (by simp)
  have hyi := IsGaussian.integrable_dual μ Y
  have hi (i : ι) : Integrable (fun p ↦ Y p.2 * X p.2 i * g i (X p.1)) (μ.prod μ) :=
    h.mul' (X.continuous.measurable.comp measurable_fst)
      ((hyl.integrable_mul (projected_lp μ X i)).comp_snd μ) i
  have hx : Integrable (fun p ↦ Y p.1 * f (X p.1)) (μ.prod μ) :=
    (h.mul X.continuous.measurable hyi).comp_fst μ
  have he (i : ι) :
      (∫ p, Y p.2 * X p.2 i * g i (X p.1) ∂μ.prod μ) =
        cov[Y,fun x ↦ X x i;μ] * ∫ x, g i (X x) ∂μ := by
    rw [covariance_eq_sub hyl (projected_lp μ X i),hy,zero_mul,sub_zero]
    conv_lhs =>
      arg 2
      ext p
      rw [mul_comm]
    rw [integral_prod_mul (fun x ↦ g i (X x)) (fun y ↦ Y y * X y i),mul_comm]
    rfl
  simp only [Finset.mul_sum,← mul_assoc,neg_mul] at hw
  have hxn : Integrable (fun p ↦ -(Y p.1 * f (X p.1))) (μ.prod μ) := hx.neg
  rw [integral_add hxn (integrable_finsetSum Finset.univ (fun i _ ↦ hi i)),integral_neg,
    integral_fun_fst (fun x ↦ Y x * f (X x)),probReal_univ,one_smul,
    integral_finsetSum _ (fun i _ ↦ hi i)] at hw
  simp_rw [he] at hw
  linarith

#print axioms stein
end
end KiwiLean.P4b.Gauss
