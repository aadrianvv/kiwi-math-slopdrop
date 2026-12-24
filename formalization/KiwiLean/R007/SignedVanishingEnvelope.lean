import KiwiLean.R007.AdverseEnvelopeBand
import KiwiLean.R007.VanishingSoftReference
/-! Full finite-window amplitude stability under arbitrary possibly random
signed perturbations. No independence of the errors is needed: the stated
deterministic envelope only bounds which outcomes the perturbed event may
add or remove. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem signed_vanishing_envelope {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃θ C:ℝ,0≤θ ∧ 0<C ∧
      Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
      ∀{η:ℝ},0<η → ∀{D:ℝ→ℝ},Tendsto D atTop (𝓝 0) → (∀ᶠ t in atTop,0≤D t) →
      ∀ E:ℝ→Set Ω,(∀t,MeasurableSet (E t)) →
      (∀ᶠ t in atTop,
        {w|∀q : ℚ,J (interior t (grid t q)) w≤-(D t*exp (-η*endDepth t (grid t q)))}⊆E t ∧
        E t⊆{w|∀q : ℚ,J (interior t (grid t q)) w≤D t*exp (-η*endDepth t (grid t q))}) →
      Tendsto (fun t=>exp (θ*t)*P.real (E t)) atTop (𝓝 C) := by
  obtain ⟨θ,C,ht,hC,hard,good⟩:=vanishing_soft_reference law
  refine ⟨θ,C,ht,hC,hard,?_⟩;intro η hη D hd dpos E _ contain
  obtain ⟨K,hK,bad⟩:=adverse_envelope_band law hη
  let H:=fun t=>P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}
  have loss:Tendsto (fun t=>1-K*D t) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (hd.const_mul K)
  have lower:Tendsto (fun t=>(1-K*D t)*(exp (θ*t)*H t)) atTop (𝓝 C) := by
    simpa only [one_mul] using loss.mul hard
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower (good hη hd dpos)
  · filter_upwards [eventually_ge_atTop (1:ℝ),hd.eventually_le_const (by norm_num : (0:ℝ)<1),dpos,contain] with t st one pos del
    have B:=bad st ⟨pos,one⟩ (grid t) (fun _=>0) (grid_mem (zero_le_one.trans st)) (fun _=>le_rfl)
    simp only [zero_sub] at B
    have L: (1-K*D t)*H t≤P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤-(D t*exp (-η*endDepth t (grid t q)))} := by dsimp [H];linarith only [B]
    calc
      _=exp (θ*t)*((1-K*D t)*H t):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (L.trans (measureReal_mono del.1)) (exp_pos _).le
  · filter_upwards [contain] with t del
    exact mul_le_mul_of_nonneg_left (measureReal_mono del.2) (exp_pos _).le
#print axioms signed_vanishing_envelope
end KiwiLean.R007.Gaussian
