import KiwiLean.R406.OrderPeak

/-! A weighted maximum gives a stronger peak condition, controlling
both large and small multiples of the selected radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Transfer

lemma high_power {g : ℂ → ℂ} {e d M ε : ℝ} (ep : 0 < e) (ed : e < d)
    (mp : 0 < M) (small : 0 < ε) (bound : ∀ z, ‖g z‖ ≤ exp (M * (1 + ‖z‖^e))) :
    ∀ᶠ z in cocompact ℂ, mass g z ≤ ε * ‖z‖^d := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop 1),
    ((tendsto_rpow_atTop (sub_pos.mpr ed)).comp tendsto_norm_cocompact_atTop).eventually
      (eventually_ge_atTop ((log 2 + 2*M)/ε))] with z zp hz
  have H : 1 ≤ ‖z‖^e := one_le_rpow zp ep.le
  have Z := (div_le_iff₀ small).mp hz
  change _ ≤ ‖z‖^(d-e) * ε at Z
  apply (mass_upper mp bound z).trans
  rw [show ‖z‖^d = ‖z‖^(d-e) * ‖z‖^e by
    rw [←rpow_add (zero_lt_one.trans_le zp),sub_add_cancel]]
  have K := mul_le_mul_of_nonneg_right Z (zero_le_one.trans H)
  linarith [mul_le_mul_of_nonneg_left H
    (show 0 ≤ log 2 + M from add_nonneg (log_nonneg (by norm_num)) mp.le)]

lemma ratio_peak {g : ℂ → ℂ} {c e d M k : ℝ} (cg : Continuous g)
    (cp : 0 < c) (ep : 0 < e) (ed : e < d) (mp : 0 < M) (kp : 0 < k)
    (bound : ∀ z, ‖g z‖ ≤ exp (M * (1 + ‖z‖^e))) (bad : Counter g c) :
    ∃ z : ℂ, k * (1 + ‖z‖^c) < mass g z ∧ ∀ w : ℂ,
      mass g (‖z‖ * w) ≤ ((1+‖z‖^c)⁻¹ + ‖w‖^c + ‖w‖^d) * mass g z := by
  have dp := ep.trans ed
  obtain ⟨y,hy⟩ := bad (2*k) (by positivity)
  have G : 2*k*(1 + ‖y‖^c) < mass g y := by
    rw [mass,lt_log_iff_exp_lt (by positivity)]
    exact hy.trans (lt_add_of_pos_left _ one_pos)
  let ε := (1+‖y‖^d)⁻¹
  have small : 0 < ε := by unfold ε;positivity
  let V (z : ℂ) := 1+‖z‖^c + ε * ‖z‖^d
  let W := fun z => mass g z / V z
  have pos (z : ℂ) : 0 < V z := by unfold V;positivity
  have Y : k < W y := by
    apply (lt_div_iff₀ (pos y)).mpr
    have H : ε * (1+‖y‖^d) = 1 := inv_mul_cancel₀ (by positivity)
    unfold V
    apply lt_of_le_of_lt _ G
    rw [mul_assoc]
    have K : 1 + ‖y‖^c + ε * ‖y‖^d ≤ 2*(1+‖y‖^c) := by
      linarith [show 0 ≤ ‖y‖^c by positivity]
    linarith [mul_le_mul_of_nonneg_left K kp.le]
  have C : Continuous W := by
    have Cv : Continuous V := by unfold V;fun_prop (disch := intros;positivity)
    exact (mass_cont cg).div Cv fun z => (pos z).ne'
  have D : ∀ᶠ z in cocompact ℂ, W z ≤ W y := by
    filter_upwards [high_power ep ed mp (mul_pos kp small) bound] with z hz
    refine le_trans ?_ Y.le
    rw [show W z = mass g z / V z from rfl,div_le_iff₀ (pos _)]
    unfold V
    linarith [show 0 ≤ k*‖z‖^c by positivity]
  obtain ⟨z,hz⟩ := C.exists_forall_ge' y D
  have H : k*V z < mass g z := (lt_div_iff₀ (pos z)).mp (Y.trans_le (hz y))
  have J : 1+‖z‖^c ≤ V z := le_add_of_nonneg_right (by positivity)
  refine ⟨z,(mul_le_mul_of_nonneg_left J kp.le).trans_lt H,fun w => ?_⟩
  have X := (div_le_div_iff₀ (pos _) (pos _)).mp (hz (‖z‖ * w))
  apply (mul_le_mul_iff_left₀ (pos z)).mp
  apply X.trans
  rw [mul_comm _ (mass g z),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg g _)
  have K : 1 ≤ (1+‖z‖^c)⁻¹ * V z :=
    (inv_mul_cancel₀ (show 1+‖z‖^c ≠ 0 by positivity)).symm.trans_le
      (mul_le_mul_of_nonneg_left J (by positivity))
  have U := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans J) (show 0 ≤ ‖w‖^c by positivity)
  have B := mul_le_mul_of_nonneg_left (show ε * ‖z‖^d ≤ V z from
    le_add_of_nonneg_left (by positivity)) (show 0 ≤ ‖w‖^d by positivity)
  rw [show V (‖z‖*w) = 1 + ‖(‖z‖:ℂ)*w‖^c + ε*‖(‖z‖:ℂ)*w‖^d from rfl,
    norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    mul_rpow (norm_nonneg _) (norm_nonneg _),mul_rpow (norm_nonneg _) (norm_nonneg _)]
  linarith

end Transfer
end KiwiLean.R406
