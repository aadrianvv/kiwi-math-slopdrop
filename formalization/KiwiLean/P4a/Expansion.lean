import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Spectral output with an additive power saving after removal of the
principal time power. Both the logarithmic-rate identification and multiplicative
power-saving formulations follow when C and δ are positive. -/
namespace KiwiLean.P4a
open Real Filter Asymptotics
open scoped Topology
noncomputable section

def Expansion (p : ℝ → ℝ) (θ C δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ T in atTop, |T^θ * p T - C| ≤ K*T^(-δ)

variable {p : ℝ → ℝ} {θ C δ K : ℝ}

theorem Expansion.of_log (hK : 0 < K)
    (he : ∀ᶠ s in atTop, |exp (θ*s)*p (exp s) - C| ≤ K*exp (-δ*s)) :
    Expansion p θ C δ := by
  refine ⟨K,hK,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually he,eventually_gt_atTop (0:ℝ)] with T ht hT
  rw [Real.exp_log hT,mul_comm θ, mul_comm (-δ)] at ht
  rwa [Real.rpow_def_of_pos hT, Real.rpow_def_of_pos hT]

theorem Expansion.normalized (h : Expansion p θ C δ) (hd : 0 < δ) :
    Tendsto (fun T ↦ T^θ*p T) atTop (𝓝 C) := by
  obtain ⟨K,_,hk⟩ := h
  have ht := (tendsto_rpow_neg_atTop hd).const_mul K
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hk) ht

theorem Expansion.eventually_pos (h : Expansion p θ C δ) (hc : 0 < C) (hd : 0 < δ) :
    ∀ᶠ T in atTop, 0 < p T := by
  filter_upwards [(h.normalized hd).eventually (lt_mem_nhds hc),
    eventually_gt_atTop (0:ℝ)] with T ht hT
  exact pos_of_mul_pos_right ht (Real.rpow_nonneg hT.le _)

theorem Expansion.log_rate (h : Expansion p θ C δ) (hc : 0 < C) (hd : 0 < δ) :
    Tendsto (fun T ↦ -log (p T)/log T) atTop (𝓝 θ) := by
  have ht := (((h.normalized hd).log hc.ne').div_atTop Real.tendsto_log_atTop).const_sub θ
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually_pos hc hd,eventually_gt_atTop (1:ℝ)] with T hp hT
  have h₀ := zero_lt_one.trans hT
  rw [Real.log_mul (by positivity) hp.ne',Real.log_rpow h₀,add_div,
    mul_div_cancel_right₀ _ (Real.log_pos hT).ne']
  ring

theorem Expansion.relative (h : Expansion p θ C δ) (hc : 0 < C) :
    (fun T ↦ p T / (C*T^(-θ)) - 1) =O[atTop] (fun T : ℝ ↦ T^(-δ)) := by
  obtain ⟨K,_,hk⟩ := h
  refine isBigO_iff.mpr ⟨K/C,?_⟩
  filter_upwards [hk,eventually_gt_atTop (0:ℝ)] with T hT ht
  have hpow := Real.rpow_pos_of_pos ht θ
  have he : p T / (C*T^(-θ)) - 1 = (T^θ*p T-C)/C := by
    rw [Real.rpow_neg ht.le]
    field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs,he,abs_div,abs_of_pos hc,abs_of_pos (Real.rpow_pos_of_pos ht (-δ)),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hT hc.le

#print axioms Expansion.of_log
#print axioms Expansion.log_rate
#print axioms Expansion.relative
end
end KiwiLean.P4a
