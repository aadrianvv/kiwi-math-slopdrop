import KiwiLean.S0003.ResolventHeatRange
import KiwiLean.S0003.ResolventHeatContinuity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Module

namespace KiwiLean.S0003
open ContinuousLinearMap Submodule Function Set MeasureTheory Filter
open scoped NNReal ENNReal RealInnerProductSpace InnerProduct Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every positive Laplace transform of the actual strongly continuous
heat is an actual variational shifted resolvent. Differentiate the
*bounded* function R u before integrating, so the possible 1/t blow-up of
the bare generator on general initial vectors causes no integrability gap. -/
theorem resolvent_heat_laplace_relation (R : H→L[ℝ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) (hi : Injective R)
    (hn : ∀ x,0≤⟪x,R x⟫) (hcon : ‖R‖≤1)
    {lam : ℝ} (hl : 0<lam) (x:H) :
    let U := ∫ t in Ioi (0:ℝ), Real.exp (-lam*t) • resolventHeat R hc hs (Real.toNNReal t) x
    R (x+(1-lam) • U)=U := by
  let u := fun t:ℝ => resolventHeat R hc hs (Real.toNNReal t) x
  let f := fun t:ℝ => Real.exp (-lam*t) • u t
  let g := fun t:ℝ => R (f t)
  let d := fun t:ℝ => (1-lam) • g t - f t
  have UC : Continuous u := (resolventHeat_continuous R hc hs x).comp continuous_real_toNNReal
  have FC : Continuous f := (continuous_const.mul continuous_id).rexp.smul UC
  have FC' : Continuous g := R.continuous.comp FC
  have FI : IntegrableOn f (Ioi 0) := by
    have H := (exp_neg_integrableOn_Ioi 0 (b:=lam) hl).const_mul ‖x‖
    apply Integrable.mono' H FC.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    change ‖Real.exp (-lam*t) • u t‖≤‖x‖*Real.exp (-lam*t)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm ‖x‖ ]
    exact mul_le_mul_of_nonneg_left (resolventHeat_contract R hc hs _ x) (Real.exp_pos _).le
  have GI : IntegrableOn g (Ioi 0) := R.integrable_comp FI
  have DI : IntegrableOn d (Ioi 0) := (Integrable.smul (1-lam) GI).sub FI
  have deriv_g (t:ℝ) (ht:t∈Ioi 0) : HasDerivAt g (d t) t := by
    have p : 0<t := ht
    let du := resolventHeatVelocity R hc hs t p x
    have U := resolventHeat_hasDerivAt R hc hs t p x
    have F := (((hasDerivAt_id' t).const_mul (-lam)).exp).smul U
    have G := R.hasFDerivAt.comp_hasDerivAt t F
    apply G.congr_deriv
    have E : R (u t-du)=u t := resolvent_heat_range R hc hs hi hn hcon p x
    rw [map_sub] at E
    change R (Real.exp (-lam*t) • du + (Real.exp (-lam*t)*(-lam*1)) • u t) = _
    have rd : R du=R (u t)-u t := by
      simpa only [sub_sub_cancel] using congrArg (fun z:H=>R (u t)-z) E
    rw [map_add,map_smul,map_smul,rd]
    unfold d g f
    rw [map_smul,smul_sub,smul_smul]
    module
  have lim : Tendsto g atTop (𝓝 0) := by
    have H : Tendsto (fun t:ℝ=>Real.exp (-lam*t)*‖x‖) atTop (𝓝 0) := by
      have A : Tendsto (fun t:ℝ=> -lam*t) atTop atBot := tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hl)
      simpa using (Real.tendsto_exp_atBot.comp A).mul_const ‖x‖
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) (fun t=>?_ ) H
    calc
      ‖g t‖≤‖R‖*‖f t‖ := R.le_opNorm _
      _ ≤ 1*‖f t‖ := mul_le_mul_of_nonneg_right hcon (norm_nonneg _)
      _ ≤ Real.exp (-lam*t)*‖x‖ := by
        unfold f
        rw [one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (resolventHeat_contract R hc hs _ x) (Real.exp_pos _).le
  have J := integral_Ioi_of_hasDerivAt_of_tendsto (FC'.continuousAt.continuousWithinAt (s:=Ici 0))
    deriv_g DI lim
  have gzero : g 0=R x := by simp [g,f,u,resolventHeat_zero]
  rw [gzero,zero_sub] at J
  change (∫ t in Ioi (0:ℝ),(1-lam) • g t-f t) = -R x at J
  have sg : IntegrableOn (fun t => (1-lam) • g t) (Ioi 0) := Integrable.smul (1-lam) GI
  rw [integral_sub sg FI,integral_smul] at J
  change (1-lam) • (∫ t in Ioi (0:ℝ),R (f t)) - (∫ t in Ioi (0:ℝ),f t) = -R x at J
  rw [R.integral_comp_comm FI] at J
  change R (x+(1-lam) • (∫ t in Ioi (0:ℝ),f t)) = ∫ t in Ioi (0:ℝ),f t
  rw [map_add,map_smul]
  apply sub_eq_zero.mp
  rw [add_sub_assoc,J,add_neg_cancel]

#print axioms resolvent_heat_laplace_relation
end
end KiwiLean.S0003
