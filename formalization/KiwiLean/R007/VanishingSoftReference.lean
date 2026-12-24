import KiwiLean.R007.FiniteReferenceScalar
import KiwiLean.R007.SoftWindowTail
/-! Every nonnegative perturbation D(T)→0 of an exponentially decaying
wall preserves the *same* independently positive hard leading constant.
The decay in distance to the closer endpoint may be arbitrarily slow. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem vanishing_soft_reference {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃θ C:ℝ,0≤θ ∧ 0<C ∧
      Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
      ∀{η:ℝ},0<η → ∀{D:ℝ→ℝ},Tendsto D atTop (𝓝 0) → (∀ᶠ t in atTop,0≤D t) →
        Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤D t*exp (-η*endDepth t (grid t q))}) atTop (𝓝 C) := by
  obtain ⟨θ,C,θ0,Cpos,H⟩:=finite_reference_prefactor law
  refine ⟨θ,C,θ0,Cpos,H,?_⟩;intro η hη D hd dpos
  obtain ⟨c,hc,K⟩:=finite_soft_tail law hη
  let h:=fun t=>P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}
  have cost : Tendsto (fun t=>exp (c*D t/(1-exp (-η)))) atTop (𝓝 1) := by
    simpa only [mul_zero,zero_div,exp_zero] using ((hd.const_mul c).div_const (1-exp (-η))).rexp
  have upper : Tendsto (fun t=>exp (c*D t/(1-exp (-η)))*(exp (θ*t)*h t)) atTop (𝓝 C) := by
    simpa only [one_mul] using cost.mul H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H upper
  · filter_upwards [dpos] with t d
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply measureReal_mono _ (measure_ne_top P _)
    exact fun w h q=>(h q).trans (mul_nonneg d (exp_pos _).le)
  · filter_upwards [eventually_ge_atTop (1:ℝ),dpos] with t ht d
    have B:=K ht d 0 (grid t) (fun _=>0) (grid_mem (zero_le_one.trans ht)) (fun _=>le_rfl)
    simp only [zero_add,pow_zero,mul_one,Nat.not_lt_zero,ite_false] at B
    exact (mul_le_mul_of_nonneg_left B (exp_pos _).le).trans_eq (by dsimp [h];ring)
#print axioms vanishing_soft_reference
end KiwiLean.R007.Gaussian
