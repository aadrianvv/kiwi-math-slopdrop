import KiwiLean.P4a.DipCover
import KiwiLean.P4b.FBMContinuous
import KiwiLean.P4b.FBMRaw

/-! A continuous realization on the *given* isonormal probability space,
not a replacement process with unspecified dependence on endpoint states.
Only countably many evaluation identities are ever used simultaneously. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem continuous_output (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
      (∀ t, ⇑(J (fbmLoad h₀ h₁ (max t 0))) =ᵐ[P] B t) ∧
      ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] fun ω ↦ exp (-(H*s))* B (exp s) ω := by
  let u := fun t ↦ fbmLoad h₀ h₁ (max t 0)
  let X := fun t ω ↦ J (u t) ω
  have hg : IsGaussianProcess X P := Isonormal.eval_process hJ u
  have hz (t) : (∫ ω, X t ω ∂P) = 0 := Isonormal.eval_mean hJ (u t)
  have hc (s t) : (∫ ω, X s ω * X t ω ∂P) = P4b.fractionalCov H (max s 0) (max t 0) :=
    (Isonormal.eval_inner J (u s) (u t)).trans
      (fbm_gram h₀ h₁ (le_max_right s 0) (le_max_right t 0))
  obtain ⟨B,hB,hpath,he⟩ := P4b.fbm_continuous h₀ (fun t ↦ Isonormal.eval_meas J (u t))
    hg hz (P4b.FBM.clamped_variance h₀ hg hz hc)
  refine ⟨B,hB,hpath,he,?_⟩
  intro s
  have hs : ⇑(J (fbmLoad h₀ h₁ (max (exp s) 0))) =ᵐ[P] B (exp s) := he (exp s)
  rw [max_eq_left (exp_pos s).le,fbmLoad_exp,map_smul] at hs
  filter_upwards [hs,Lp.coeFn_smul (exp (H*s)) (J (lampertiLoad h₀ h₁ s))] with ω h h'
  rw [← h,h',Pi.smul_apply,smul_eq_mul,exp_neg,inv_mul_cancel_left₀ (exp_ne_zero _)]

theorem lamperti_regular [Countable ι]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) (q : ι → ℝ) :
    WindowRegular P q (fun ω i ↦ J (lampertiLoad h₀ h₁ (s+q i)) ω) := by
  obtain ⟨B,_,hpath,_,he⟩ := continuous_output hJ h₀ h₁
  intro A _ hA
  filter_upwards [ae_all_iff.mpr (fun i ↦ he (s+q i))] with ω hω
  have h : (fun i ↦ J (lampertiLoad h₀ h₁ (s+q i)) ω) =
      (fun t ↦ exp (-(H*(s+t))) * B (exp (s+t)) ω) ∘ q := funext hω
  rw [h]
  exact hA _ ((by fun_prop : Continuous (fun t ↦ exp (-(H*(s+t))))).mul
    ((hpath ω).comp (by fun_prop : Continuous (fun t ↦ exp (s+t)))))

#print axioms continuous_output
#print axioms lamperti_regular
end
end KiwiLean.P4a
