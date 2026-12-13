import KiwiLean.P4a.UnitBall
import KiwiLean.P4a.CountableBarrier
import KiwiLean.P4a.LampertiNoise

/-! Compare the given fBM with the hidden-state output on any countable
family of log times. All pointwise identities inside L² are transported
only modulo null sets before intersecting over that family. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ} [Countable ι]

theorem fbm_barrier_law (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (u : ι → ℝ) :
    F.μ {ω | ∀ i, F.B (exp (u i)) ω ≤ 1} =
      P {ω | ∀ i, J (lampertiLoad h₀ h₁ (u i)) ω ≤ exp (-(H * u i))} := by
  let v (i : ι) := fbmLoad h₀ h₁ (exp (u i))
  have hc (i j : ι) : cov[F.B (exp (u i)),F.B (exp (u j));F.μ] =
      cov[⇑(J (v i)),⇑(J (v j));P] := by
    rw [covariance_eq_sub (F.gaussian.hasGaussianLaw_eval _).memLp_two
          (F.gaussian.hasGaussianLaw_eval _).memLp_two,F.centered,zero_mul,sub_zero,
        covariance_eq_sub (Lp.memLp _) (Lp.memLp _),Isonormal.eval_mean hJ,zero_mul,sub_zero]
    simp only [Pi.mul_apply]
    rw [F.second _ _ (exp_pos _).le (exp_pos _).le,Isonormal.eval_inner]
    exact (fbm_gram h₀ h₁ (exp_pos (u i)).le (exp_pos (u j)).le).symm
  refine (countable_barrier_eq (F.gaussian.comp_right (fun i ↦ exp (u i)))
    (Isonormal.eval_process hJ v) (fun i ↦ F.measurable _) (fun i ↦ Isonormal.eval_meas J _)
    (fun i ↦ F.centered _) (fun i ↦ Isonormal.eval_mean hJ _) hc (fun _ ↦ 1)).trans ?_
  have hscale (i : ι) :
      ∀ᵐ ω ∂P, J (v i) ω = exp (H*u i) * J (lampertiLoad h₀ h₁ (u i)) ω := by
    rw [show v i = _ from fbmLoad_exp h₀ h₁ (u i),map_smul]
    exact Lp.coeFn_smul _ _
  apply measure_congr
  filter_upwards [ae_all_iff.mpr hscale] with ω hω
  apply propext
  apply forall_congr'
  intro i
  rw [hω i,Real.exp_neg,← one_div,le_div_iff₀' (exp_pos _)]

theorem past_barrier_pos (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (u : ι → ℝ) (hu : ∀ i, u i ≤ 0) :
    0 < P {ω | ∀ i, J (lampertiLoad h₀ h₁ (u i)) ω ≤ exp (-(H * u i))} := by
  rw [← fbm_barrier_law F hJ h₀ h₁ u]
  have hp := unit_survival_pos F
  have ha : 0 < F.μ {ω | ∀ t ∈ Icc 0 1, F.B t ω ≤ 1} :=
    ENNReal.toReal_pos_iff.mp hp |>.1
  exact ha.trans_le (measure_mono fun ω h i ↦ h _
    ⟨(exp_pos _).le,Real.exp_le_one_iff.mpr (hu i)⟩)

#print axioms fbm_barrier_law
#print axioms past_barrier_pos
end
end KiwiLean.P4a
