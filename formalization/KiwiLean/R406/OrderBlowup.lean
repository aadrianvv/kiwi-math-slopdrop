import KiwiLean.R406.DiskChart
import KiwiLean.R406.OrderPeak
import KiwiLean.R406.AngleBasics

/-! Compact-scale bounds on an entire function at the selected peaks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer

structure Wide (a : ℝ) : Prop where
  lo : π/3 < a
  hi : a < π

structure Blowup (g : ℂ → ℂ) (a : ℝ) where
  entire : Differentiable ℂ g
  axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t
  pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)
  angle : Wide a
  r : ℝ → ℝ
  L : ℝ → ℝ
  dir : ℝ → ℂ
  rad : Tendsto r atTop atTop
  big : Tendsto L atTop atTop
  central : Tendsto (fun n => log ‖g (-(r n:ℂ))‖ / L n) atTop (𝓝 0)
  bounded : ∀ R : ℝ, 0 < R → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ R → mass g (r n*w) ≤ K * L n
  peak : ∀ᶠ n in atTop, ‖dir n‖ = 1 ∧ mass g (r n * dir n) = L n

theorem blowup {g : ℂ → ℂ} {a : ℝ}
    (entire : Differentiable ℂ g) (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t))
    (ha : Wide a) (fin : ∃ c : ℝ, 0 < c ∧ OrderAtMost g c)
    {c B : ℝ} (cp : 0 < c) (bp : 0 < B)
    (central : ∀ᶠ x : ℝ in atTop, |log ‖g (-(exp x:ℂ))‖| ≤ B * exp (c*x))
    (bad : Counter g c) : Nonempty (Blowup g a) := by
  obtain ⟨e,ep,h⟩ := fin
  obtain ⟨M,mp,U⟩ := h (e+1) (by linarith)
  have ex (n : ℝ) := peak entire.continuous cp (by linarith : 0 < e+1) mp
    (zero_lt_one.trans_le (le_max_left 1 n)) U bad
  choose Z V H using ex
  let r (n : ℝ) := ‖Z n‖
  let L (n : ℝ) := mass g (Z n)
  have low (n : ℝ) : max 1 n * (1+(r n)^c) < L n := V n
  have large (n : ℝ) : max 1 n < L n := by
    apply lt_of_le_of_lt _ (low n)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have big : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    exact (hn.trans (le_max_right _ _)).trans (large n).le
  have rad : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) b).exists_bound_of_continuousOn
      (mass_cont entire.continuous).continuousOn
    filter_upwards [big.eventually (eventually_gt_atTop D)] with n hn
    by_contra! h
    exact hn.not_ge ((le_abs_self (L n)).trans (hD _ (mem_closedBall_zero_iff.mpr h.le)))
  refine ⟨⟨entire,axis,pair,ha,r,L,fun n => Z n / r n,rad,big,?_,?_,?_⟩⟩
  · have T : Tendsto (fun n : ℝ => B / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    apply squeeze_zero_norm' _ T
    filter_upwards [rad.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0,
      big.eventually (eventually_gt_atTop 0),(tendsto_log_atTop.comp rad).eventually central]
      with n rn np lp D
    have rp := zero_lt_one.trans_le rn
    change |log ‖g (-(exp (log (r n)):ℂ))‖| ≤ B * exp (c*log (r n)) at D
    rw [exp_log rp,mul_comm c,←rpow_def_of_pos rp] at D
    rw [norm_eq_abs,abs_div,abs_of_pos lp,div_le_div_iff₀ lp np]
    apply (mul_le_mul_of_nonneg_right D np.le).trans
    have E : n*(1+(r n)^c) < L n :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (low n)
    linarith [mul_lt_mul_of_pos_left E bp,mul_pos bp np]
  · intro R rp
    refine ⟨2+R^c+R^(e+1+1),by positivity,Eventually.of_forall fun n w hw => ?_⟩
    apply (H n w).trans
    exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
      (rpow_le_rpow (norm_nonneg w) hw cp.le))
      (rpow_le_rpow (norm_nonneg w) hw (by linarith))) (mass_nonneg g _)
  filter_upwards [rad.eventually (eventually_gt_atTop 0)] with n rp
  have nz : (r n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rp.ne'
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos rp,mul_div_cancel₀ _ nz]
  exact ⟨div_self rp.ne',rfl⟩

end Transfer
end KiwiLean.R406
