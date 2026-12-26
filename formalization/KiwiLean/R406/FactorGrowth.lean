import KiwiLean.R406.FactorQuotient
import KiwiLean.R406.RayOrders

/-! Growth order is preserved under division when the quotient is entire. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

private theorem translated_power {a z x : ℂ} {c : ℝ} (cp : 0 ≤ c)
    (hx : ‖x‖ = 4*(1+‖a‖+‖z‖)) :
    1 + ‖x+a‖ ^ c ≤ (1+(10*(1+‖a‖))^c)*(1+‖z‖^c) := by
  let K := 10*(1+‖a‖)
  have kp : 0 < K := by unfold K; positivity
  have b : ‖x+a‖ ≤ K * max 1 ‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    unfold K
    rw [hx]
    rcases le_total ‖z‖ 1 with h|h
    · rw [max_eq_left h];linarith [norm_nonneg a]
    · rw [max_eq_right h];nlinarith [norm_nonneg a]
  have h := Real.rpow_le_rpow (norm_nonneg _) b cp
  rw [Real.mul_rpow kp.le (by positivity)] at h
  have j : max 1 ‖z‖ ^ c ≤ 1 + ‖z‖^c := by
    rcases le_total ‖z‖ 1 with l|l
    · rw [max_eq_left l,Real.one_rpow]
      exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right l]
      exact le_add_of_nonneg_left zero_le_one
  change _ ≤ (1+K^c)*(1+‖z‖^c)
  rw [add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right (by positivity))
    (h.trans (mul_le_mul_of_nonneg_left j (by positivity)))

theorem OrderAtMost.quotient {f g : ℂ → ℂ} {ρ : ℝ} (p : 0 ≤ ρ)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (ne : ∃ a, g a ≠ 0) (og : OrderAtMost g ρ)
    (ofg : OrderAtMost (fun z => f z * g z) ρ) : OrderAtMost f ρ := by
  obtain ⟨a,ga⟩ := ne
  intro c hc
  obtain ⟨A,ap,bg⟩ := og c hc
  obtain ⟨B,bp,bfg⟩ := ofg c hc
  let C := A+B+|Real.log ‖g a‖|
  let T := 1+(10*(1+‖a‖))^c
  have cp : 0 < C := by unfold C; positivity
  have tp : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have tp' := zero_lt_one.trans_le tp
  refine ⟨6*(C*T),by positivity,fun z => ?_⟩
  let R := 4*(1+‖a‖+‖z‖)
  let M := C*T*(1+‖z‖^c)
  have mp : 0 < M := by unfold M; positivity
  have lo : Real.exp (-M) ≤ ‖g (0+a)‖ := by
    have le : C ≤ M := le_trans (le_mul_of_one_le_right cp.le tp)
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    rw [zero_add,←Real.log_le_log_iff (Real.exp_pos _) (norm_pos_iff.mpr ga), Real.log_exp]
    unfold C at le
    linarith [neg_le_abs (Real.log ‖g a‖)]
  have ub (x : ℂ) (hx : ‖x‖ = R) : C*(1+‖x+a‖^c) ≤ M := by
    unfold M
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (translated_power (p.trans hc.le) hx) cp.le
  have hh := Disk.quotient (f := fun x => f (x+a)) (g := fun x => g (x+a))
    (by fun_prop) (by fun_prop) (show 0 < R by unfold R; positivity) mp lo
    (fun x hx => (bg (x+a)).trans (Real.exp_le_exp.mpr (le_trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [abs_nonneg (Real.log ‖g a‖)] : A ≤ C)
        (by positivity)) (ub x hx))))
    (fun x hx => (bfg (x+a)).trans (Real.exp_le_exp.mpr (le_trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith [abs_nonneg (Real.log ‖g a‖)] : B ≤ C)
        (by positivity)) (ub x hx))))
    (show ‖z-a‖ ≤ R/4 by unfold R; linarith [norm_sub_le z a])
  rw [sub_add_cancel] at hh
  rwa [mul_assoc 6]

#print axioms OrderAtMost.quotient
end KiwiLean.R406
