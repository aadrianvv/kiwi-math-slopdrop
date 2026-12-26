import KiwiLean.R406.FactorAtZero
import KiwiLean.R406.FactorProduct
import Mathlib.Analysis.Complex.Liouville

/-! A zero-free entire function of minimal exponential type is constant.
Division by a power at a nonzero root preserves this type. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace MinimalType
variable {f g : ℂ → ℂ}

lemma of_bound (ne : f 0 ≠ 0)
    (bound : ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ z, ‖f z‖ ≤ A * exp (ε*‖z‖)) :
    MinimalType f := by
  intro ε ep
  obtain ⟨A,ap,H⟩ := bound ε ep
  have p := norm_pos_iff.mpr ne
  let M := A / ‖f 0‖
  have mp : 0 < M := div_pos ap p
  refine ⟨M,mp,fun z => (H z).trans ?_⟩
  rw [exp_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_comm,←div_le_iff₀ p]
  exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp M)

lemma remove {x : ℂ} {n : ℕ} (h : MinimalType f)
    (dg : Differentiable ℂ g) (g0 : g 0 ≠ 0)
    (eq : ∀ z, f z = (z-x)^n*g z) : MinimalType g := by
  apply of_bound g0
  intro ε ep
  obtain ⟨M,_,H⟩ := h ε ep
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) (1+‖x‖)).exists_bound_of_continuousOn
    dg.continuous.continuousOn
  let A := max 1 (max B (‖f 0‖ * exp M))
  have ap : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A,ap,fun z => ?_⟩
  rcases le_or_gt ‖z‖ (1+‖x‖) with l|l
  · exact (hB z (mem_closedBall_zero_iff.mpr l)).trans
      ((le_max_of_le_right (le_max_left _ _)).trans
        (le_mul_of_one_le_right ap.le (one_le_exp (by positivity))))
  have q : 1 ≤ ‖z-x‖ := by linarith [norm_sub_norm_le z x]
  have K := H z
  rw [eq z,norm_mul,norm_pow,exp_add,←mul_assoc ‖f 0‖] at K
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ q (n := n))).trans
    (K.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (exp_pos _).le))

lemma bounded {z : ℂ} (h : MinimalType f) (D : Differentiable ℂ f)
    (nz : ∀ z, f z ≠ 0) : ‖f z‖ ≤ ‖f 0‖ := by
  have aux (ε : ℝ) (ep : 0 < ε) : ‖f z‖ ≤ ‖f 0‖ * exp (8*ε*‖z‖) := by
    obtain ⟨M,mp,H⟩ := h ε ep
    let R := 1 + 2*‖z‖ + M/ε
    have rp : 0 < R := by unfold R;positivity
    have rb : M ≤ ε*R := by
      rw [mul_comm,←div_le_iff₀ ep]
      unfold R;linarith [norm_nonneg z]
    have rz : 2*‖z‖ < R := by unfold R;linarith [div_pos mp ep]
    have nr := norm_nonneg z
    have wz := mem_ball_zero_iff.mpr (by linarith : ‖z‖ < R)
    obtain ⟨L,h0,dL,e⟩ := disk_log rp D.differentiableOn (fun z _ => nz z)
    have U : MapsTo L (ball 0 R) {v : ℂ | v.re ≤ 2*ε*R} := by
      intro w hw
      change (L w).re ≤ 2*ε*R
      have K := H w
      rw [e w hw,norm_mul,Complex.norm_exp,mul_le_mul_iff_right₀ (norm_pos_iff.mpr (nz 0)),
        exp_le_exp] at K
      linarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) ep]
    have B := Complex.borelCaratheodory_zero (by positivity : 0 < 2*ε*R) dL U rp wz h0
    rw [e z wz,norm_mul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply exp_le_exp.mpr
    apply ((Complex.re_le_norm _).trans B).trans
    rw [div_le_iff₀ (by linarith : 0 < R-‖z‖)]
    linarith [mul_le_mul_of_nonneg_left rz.le (show 0 ≤ ε * ‖z‖ by positivity)]
  have C : Continuous (fun ε : ℝ => ‖f 0‖ * exp (8*ε*‖z‖)) := by fun_prop
  have H := ge_of_tendsto ((C.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono aux)
  simpa using H

lemma constant (h : MinimalType f) (D : Differentiable ℂ f) (nz : ∀ z, f z ≠ 0) :
    ∀ z, f z = f 0 := by
  have H := Complex.eventually_eq_of_isLocalMax_norm
    (f := f) (c := 0) (Eventually.of_forall D)
    (Eventually.of_forall fun _ => h.bounded D nz)
  have E : f = fun _ => f 0 := (D.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    analyticOnNhd_const H
  exact fun z => congrFun E z

end MinimalType
end KiwiLean.R406
