import KiwiLean.P4a.MovingCountable
import KiwiLean.P4a.CountableBarrier
import KiwiLean.P4a.LampertiNoise
import KiwiLean.P4b.FBMProcess

/-! Move the given fBM to the log-time stationary output on arbitrary
observation sets, with arbitrary deterministic thresholds. A countable
dense subset of the time-threshold graph suffices for both processes. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4b
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

variable {ι Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ} {X : ℝ → Ω → ℝ}

theorem countable_law [Countable ι] (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (u d : ι → ℝ) :
    F.μ {ω | ∀ i, F.B (exp (u i)) ω ≤ d i} =
      P {ω | ∀ i, exp (H*u i) * X (u i) ω ≤ d i} := by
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
    (fun i ↦ F.centered _) (fun i ↦ Isonormal.eval_mean hJ _) hc d).trans ?_
  have hscale (i : ι) :
      ∀ᵐ ω ∂P, J (v i) ω = exp (H*u i) * X (u i) ω := by
    rw [show v i = _ from fbmLoad_exp h₀ h₁ (u i),map_smul]
    exact (Lp.coeFn_smul _ _).trans ((he _).const_smul _)
  apply measure_congr
  filter_upwards [ae_all_iff.mpr hscale] with ω hω
  exact propext (forall_congr' fun i ↦ by rw [hω i])

theorem actual_law (F : FBM H)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1)
    (he : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (S : Set ℝ) (b : ℝ → ℝ) :
    F.μ {ω | ∀ t ∈ S, F.B (exp t) ω ≤ b (exp t)} =
      P (actual X S (barrier H b)) := by
  obtain ⟨U,_,hu,h⟩ := countable_tests S (fun t ↦ b (exp t))
  let _ := hu.to_subtype
  refine Eq.trans ?_ ((countable_law F hJ h₀ h₁ he (fun i : U ↦ (i:ℝ))
    (fun i ↦ b (exp i))).trans ?_)
  · apply congrArg F.μ
    ext ω
    exact (h _ ((F.paths ω).comp continuous_exp)).trans (by simp)
  apply measure_congr
  filter_upwards [hc] with ω hω
  have hh := h (fun t ↦ exp (H*t)*X t ω) ((by fun_prop : Continuous
    (fun t ↦ exp (H*t))).mul hω)
  apply propext
  refine Iff.trans (by simpa only [Subtype.forall] using hh.symm :
    _ ↔ ∀ t ∈ S, exp (H*t)*X t ω ≤ b (exp t)) ?_
  refine forall_congr' fun t ↦ forall_congr' fun _ ↦ ?_
  rw [barrier,neg_mul,exp_neg,← div_eq_inv_mul,le_div_iff₀' (exp_pos _)]

#print axioms countable_law
#print axioms actual_law
end
end KiwiLean.P4a.Moving
