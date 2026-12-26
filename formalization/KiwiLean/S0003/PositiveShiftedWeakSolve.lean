import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic
/-! Genuine L² order argument for the *positive-shift* weak problem.
An arbitrary minimizer which can be replaced by its positive part at no
energy cost is nonnegative for nonnegative data. This requires neither
smoothness of the minimizing function nor any monotonicity of the
unshifted mean-zero inverse. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory
open scoped RealInnerProductSpace
variable {M:Type*} [MeasurableSpace M] {ν:Measure M}
theorem l2_positive_negative_split (u:Lp ℝ 2 ν):
    u=Lp.posPart u-Lp.negPart u ∧
    ⟪Lp.posPart u,Lp.negPart u⟫=0:=by
  constructor
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub (Lp.posPart u) (Lp.negPart u),Lp.coeFn_posPart u,
      Lp.coeFn_negPart_eq_max u] with x hs hp hn
    rw [hs]
    change u x=(Lp.posPart u x)-(Lp.negPart u x)
    rw [hp,hn]
    by_cases h:0≤u x
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),zero_sub,neg_neg]
  · rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_posPart u,Lp.coeFn_negPart_eq_max u] with x hp hn
    rw [hp,hn,Real.inner_apply]
    by_cases h:0≤u x
    · simp [max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right (le_of_not_ge h)]

theorem l2_forcing_contraction (f u:Lp ℝ 2 ν) (nn:∀ᵐ x ∂ν,0≤f x):
    ‖u‖^2=‖Lp.posPart u‖^2+‖Lp.negPart u‖^2 ∧ ⟪f,u⟫≤⟪f,Lp.posPart u⟫:=by
  obtain ⟨de,ortho⟩:=l2_positive_negative_split u
  constructor
  · calc
      ‖u‖^2=‖Lp.posPart u-Lp.negPart u‖^2 := congrArg (fun z:Lp ℝ 2 ν=>‖z‖^2) de
      _ = _ := by rw [norm_sub_sq_real,ortho];ring
  · calc
      _ = ⟪f,Lp.posPart u⟫-⟪f,Lp.negPart u⟫ := by conv_lhs=>rw [de];rw [inner_sub_right]
      _ ≤ _ :=by
        apply sub_le_self
        rw [L2.inner_def]
        apply integral_nonneg_of_ae
        filter_upwards [nn,Lp.coeFn_negPart_eq_max u] with x hf hn
        rw [Real.inner_apply,hn]
        positivity

theorem positive_shifted_weak_minimizer (f u:Lp ℝ 2 ν) (nn:∀ᵐ x ∂ν,0≤f x)
    (E:Lp ℝ 2 ν→ℝ) (trunc:E (Lp.posPart u)≤E u) {lam:ℝ} (lp:0<lam)
    (compare:E u+lam*‖u‖^2-2*⟪f,u⟫ ≤ E (Lp.posPart u)+lam*‖Lp.posPart u‖^2-2*⟪f,Lp.posPart u⟫):
    u=Lp.posPart u ∧ ∀ᵐ x ∂ν,0≤u x:=by
  obtain ⟨sq,load⟩:=l2_forcing_contraction f u nn
  have negzero:Lp.negPart u=0:=by
    by_contra h
    have d:=mul_pos lp (sq_pos_of_pos (norm_pos_iff.mpr h))
    rw [sq,mul_add] at compare
    linarith
  have us:= (l2_positive_negative_split u).1
  rw [negzero,sub_zero] at us
  refine ⟨us,?_⟩
  have ae:∀ᵐ x ∂ν,u x=Lp.posPart u x:=Filter.Eventually.of_forall (fun x=>congrArg (fun z:Lp ℝ 2 ν=>z x) us)
  filter_upwards [ae,Lp.coeFn_posPart u] with x same hx
  exact (le_max_right _ _).trans_eq ((same.trans hx).symm)

#print axioms l2_positive_negative_split
#print axioms l2_forcing_contraction
#print axioms positive_shifted_weak_minimizer
end KiwiLean.S0003

