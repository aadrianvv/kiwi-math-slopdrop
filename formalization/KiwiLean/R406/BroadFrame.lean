import KiwiLean.R406.BroadRays
import KiwiLean.R406.BroadPeak

/-! A sequence of large scales with upper bounds of order strictly
below the second mode. At small radii the bound tends to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer

structure Frame (g : ℂ → ℂ) (a : ℝ) extends Rays g a where
  d : ℝ
  dp : 1 < d
  dq : d * gap a < π
  r : ℝ → ℝ
  L : ℝ → ℝ
  dir : ℝ → ℂ
  rad : Tendsto r atTop atTop
  big : Tendsto L atTop atTop
  upper : ∀ n : ℝ, ∀ w : ℂ, mass g (r n*w) ≤
    ((1+(r n)^(1/2:ℝ))⁻¹ + ‖w‖^(1/2:ℝ) + ‖w‖^d) * L n
  peak : ∀ᶠ n in atTop, ‖dir n‖ = 1 ∧ mass g (r n * dir n) = L n

variable {g : ℂ → ℂ} {a : ℝ}

theorem Rays.frame (S : Rays g a) : Nonempty (Frame g a) := by
  let ρ := sectorOrder a
  have p := S.angle.rate
  have gp := S.angle.gap_pos
  have h : ρ * gap a = π/2 := by unfold ρ sectorOrder;field_simp
  have rp : 1 < ρ := p
  let d := 3*ρ/2
  obtain ⟨e,he,ed⟩ := exists_between (by unfold d;linarith : ρ < d)
  obtain ⟨M,mp,U⟩ := S.order e he
  have ex (n : ℝ) := ratio_peak S.entire.continuous (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 0 < e) ed mp (zero_lt_one.trans_le (le_max_left 1 n)) U S.counter
  choose Z V H using ex
  let r (n : ℝ) := ‖Z n‖
  let L (n : ℝ) := mass g (Z n)
  have large (n : ℝ) : max 1 n < L n := by
    apply lt_of_le_of_lt _ (V n)
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  have big : Tendsto L atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    exact (hn.trans (le_max_right _ _)).trans (large n).le
  have rad : Tendsto r atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨D,hD⟩ := (isCompact_closedBall (0:ℂ) b).exists_bound_of_continuousOn
      (mass_cont S.entire.continuous).continuousOn
    filter_upwards [big.eventually (eventually_gt_atTop D)] with n hn
    by_contra! h
    exact hn.not_ge ((le_abs_self (L n)).trans (hD _ (mem_closedBall_zero_iff.mpr h.le)))
  refine ⟨⟨S,d,by unfold d;linarith,by unfold d;linarith [pi_pos],r,L,fun n => Z n / r n,
    rad,big,H,?_⟩⟩
  filter_upwards [rad.eventually (eventually_gt_atTop 0)] with n rn
  have nz : (r n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rn.ne'
  rw [norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos rn,mul_div_cancel₀ _ nz]
  exact ⟨div_self rn.ne',rfl⟩

namespace Frame
variable (S : Frame g a)

lemma decay : Tendsto (fun n => (1+(S.r n)^(1/2:ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp S.rad))

lemma bounded (R : ℝ) (rp : 0 < R) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ R → mass g (S.r n*w) ≤ K * S.L n := by
  refine ⟨1+R^(1/2:ℝ)+R^S.d,by positivity,?_⟩
  filter_upwards [S.decay.eventually (gt_mem_nhds one_pos),
    S.big.eventually (eventually_gt_atTop 0)] with n hn hp
  intro w hw
  apply (S.upper _ _).trans
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add (le_of_lt hn)
    (rpow_le_rpow (norm_nonneg w) hw (by norm_num)))
    (rpow_le_rpow (norm_nonneg w) hw (by linarith [S.dp]))) hp.le

end Frame
end Transfer
end KiwiLean.R406
