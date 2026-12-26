import KiwiLean.R406.RayOrders
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Selecting scales with excessive growth, without assuming regularity
of the maximum modulus. A small higher-power penalty forces a maximum
and supplies local upper bounds at every fixed multiple of its radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer

def mass (g : ℂ → ℂ) (z : ℂ) := log (1 + ‖g z‖)

lemma mass_nonneg (g : ℂ → ℂ) (z : ℂ) : 0 ≤ mass g z :=
  log_nonneg (le_add_of_nonneg_right (norm_nonneg _))

lemma mass_cont {g : ℂ → ℂ} (cg : Continuous g) : Continuous (mass g) :=
  (continuous_const.add cg.norm).log (fun z => show 1+‖g z‖ ≠ 0 by positivity)

lemma mass_upper {g : ℂ → ℂ} {e M : ℝ} (mp : 0 < M)
    (bound : ∀ z, ‖g z‖ ≤ exp (M * (1 + ‖z‖^e))) (z : ℂ) :
    mass g z ≤ log 2 + M * (1 + ‖z‖^e) := by
  have H := one_le_exp_iff.mpr (show 0 ≤ M * (1 + ‖z‖^e) by positivity)
  rw [mass,log_le_iff_le_exp (by positivity),exp_add,exp_log (by norm_num : (0:ℝ) < 2)]
  linarith [bound z]

lemma dominated {g : ℂ → ℂ} {e M ε : ℝ} (ep : 0 < e) (mp : 0 < M) (small : 0 < ε)
    (bound : ∀ z, ‖g z‖ ≤ exp (M * (1 + ‖z‖^e))) :
    ∀ᶠ z in cocompact ℂ, mass g z ≤ ε * ‖z‖^(e+1) := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1),
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop ((log 2 + 2*M)/ε))]
    with z zp hz
  have H : 1 ≤ ‖z‖^e := one_le_rpow zp ep.le
  have Z := (div_le_iff₀ small).mp hz
  apply (mass_upper mp bound z).trans
  rw [rpow_add (zero_lt_one.trans_le zp),rpow_one]
  have K := mul_le_mul_of_nonneg_right Z (zero_le_one.trans H)
  linarith [mul_le_mul_of_nonneg_left H
    (show 0 ≤ log 2 + M from add_nonneg (log_nonneg (by norm_num)) mp.le)]

def Counter (g : ℂ → ℂ) (c : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ z, exp (M * (1 + ‖z‖^c)) < ‖g z‖

lemma peak {g : ℂ → ℂ} {c e M k : ℝ} (cg : Continuous g)
    (cp : 0 < c) (ep : 0 < e) (mp : 0 < M) (kp : 0 < k)
    (bound : ∀ z, ‖g z‖ ≤ exp (M * (1 + ‖z‖^e))) (bad : Counter g c) :
    ∃ z : ℂ, k * (1 + ‖z‖^c) < mass g z ∧ ∀ w : ℂ,
      mass g (‖z‖ * w) ≤ (2 + ‖w‖^c + ‖w‖^(e+1)) * mass g z := by
  obtain ⟨y,hy⟩ := bad k kp
  have G : k*(1 + ‖y‖^c) < mass g y := by
    rw [mass,lt_log_iff_exp_lt (by positivity)]
    exact hy.trans (lt_add_of_pos_left _ one_pos)
  let ε := (mass g y - k*(1+‖y‖^c))/(1+‖y‖^(e+1))
  have small : 0 < ε := div_pos (sub_pos.mpr G) (by positivity)
  have E : ε * (1+‖y‖^(e+1)) = mass g y - k*(1+‖y‖^c) :=
    div_mul_cancel₀ _ (by positivity)
  let score (z : ℂ) := mass g z - k*(1+‖z‖^c) - ε * ‖z‖^(e+1)
  have Sy : 0 < score y := by unfold score;linarith
  have Cs : Continuous score := by
    unfold score
    have := mass_cont cg
    fun_prop (disch := intros;positivity)
  have D : ∀ᶠ z in cocompact ℂ, score z ≤ score y := by
    filter_upwards [dominated ep mp small bound] with z hz
    unfold score
    unfold score at Sy
    linarith [show 0 < k * (1+‖z‖^c) by positivity]
  obtain ⟨z,hz⟩ := Cs.exists_forall_ge' y D
  have P := Sy.trans_le (hz y)
  unfold score at P
  have M₁ : k*(1+‖z‖^c) < mass g z := by
    linarith [show 0 ≤ ε * ‖z‖^(e+1) by positivity]
  have M₂ : ε * ‖z‖^(e+1) ≤ mass g z := by
    linarith [show 0 < k * (1+‖z‖^c) by positivity]
  refine ⟨z,M₁,fun w => ?_⟩
  have H := hz (‖z‖ * w)
  unfold score at H
  rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mul_rpow (norm_nonneg _) (norm_nonneg _),mul_rpow (norm_nonneg _) (norm_nonneg _)] at H
  have K : k*‖z‖^c ≤ mass g z := by linarith
  linarith [mul_le_mul_of_nonneg_right K (show 0 ≤ ‖w‖^c by positivity),
    mul_le_mul_of_nonneg_right M₂ (show 0 ≤ ‖w‖^(e+1) by positivity),
    show 0 ≤ k*‖z‖^c by positivity,show 0 ≤ ε * ‖z‖^(e+1) by positivity,mass_nonneg g z]

end Transfer
end KiwiLean.R406
