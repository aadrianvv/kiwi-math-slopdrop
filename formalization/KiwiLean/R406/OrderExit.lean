import KiwiLean.R406.OrderCarry
import KiwiLean.R406.OrderSlit

/-! Any maximizing direction has a fixed nonreal point nearby retaining
a positive fraction of the peak. This contradicts the slit-plane limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer

lemma nonreal_near (z : ℂ) {ε : ℝ} (ep : 0 < ε) :
    ∃ w : ℂ, w.im ≠ 0 ∧ dist z w < ε := by
  by_cases h : z.im = 0
  · let t := ε/2
    have tp : 0 < t := half_pos ep
    refine ⟨z+t*Complex.I,?_,?_⟩
    · simp [h,tp.ne']
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,norm_eq_abs,abs_of_pos tp]
    exact half_lt_self ep
  exact ⟨z,h,by rwa [dist_self]⟩

namespace Blowup

variable {g : ℂ → ℂ} {a : ℝ} (S : Blowup g a)

lemma direction {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ z, ‖z‖ = 1 ∧ Tendsto S.dir (u : Filter ℝ) (𝓝 z) := by
  have K : sphere (0:ℂ) 1 ∈ u.map S.dir :=
    (S.peak.filter_mono hu).mono fun _ h => mem_sphere_zero_iff_norm.mpr h.1
  obtain ⟨z,hz,H⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds' _ K
  exact ⟨z,mem_sphere_zero_iff_norm.mp hz,H⟩

include S
theorem impossible : False := by
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨z,hz,T⟩ := S.direction hu
  obtain ⟨f,δ,dp,D,upper,lower,N⟩ := S.local_chart hz
  let R := δ/2
  have rp : 0 < R := half_pos dp
  obtain ⟨K,kp,hK⟩ := S.bounded (1+R) (by positivity)
  have ep : 0 < R/(8*K+1) := by positivity
  obtain ⟨w,nw,hw⟩ := nonreal_near z ep
  have W := (S.off_axis hu w nw).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have X : ∀ᶠ n in (u : Filter ℝ), dist (S.dir n) w < R/(8*K+1) :=
    (T.dist tendsto_const_nhds).eventually (gt_mem_nhds hw)
  have K₀ := (S.rad.eventually (eventually_gt_atTop 0)).filter_mono hu
  have K₁ := (S.big.eventually (eventually_gt_atTop 0)).filter_mono hu
  have K₂ := (S.big.eventually (eventually_gt_atTop (2*log 3))).filter_mono hu
  have K₃ := (hK.and S.peak).filter_mono hu
  have K₄ := T.eventually (ball_mem_nhds z rp)
  obtain ⟨n,wr,dx,dz,rp',lp,hp,mn,cn⟩ :=
    (W.and (X.and (K₄.and (K₀.and (K₁.and (K₂.and K₃)))))).exists
  let F (x : ℂ) := f (S.r n*(S.dir n+x))
  have diff : DifferentiableOn ℂ F (ball 0 R) :=
    D.comp_differentiableOn (differentiableOn_const _ |>.mul
      ((differentiableOn_const _).add differentiableOn_id))
  have ne (x : ℂ) (hx : x ∈ ball (0:ℂ) R) : F x ≠ 0 := by
    apply N _ _ _ rp'
    have Y := dist_triangle (S.dir n+x) (S.dir n) z
    rw [dist_eq_norm (S.dir n+x) (S.dir n),add_sub_cancel_left] at Y
    have X := mem_ball_zero_iff.mp hx
    have Z := mem_ball.mp dz
    rw [mem_ball]
    unfold R at X Z
    linarith
  have B (x : ℂ) (hx : x ∈ ball (0:ℂ) R) : log ‖F x‖ ≤ K * S.L n := by
    have J : ‖S.dir n+x‖ ≤ 1 + R :=
      (norm_add_le ..).trans (add_le_add cn.1.le (mem_ball_zero_iff.mp hx).le)
    exact (log_le_log (norm_pos_iff.mpr (ne x hx)) (lower _)).trans (mn _ J)
  have H : S.L n / 2 ≤ log ‖F 0‖ := by
    unfold F
    rw [add_zero,←cn.2]
    exact central_high (upper _) (by rwa [cn.2])
  have L : ‖w-S.dir n‖ < R/(8*K+1) := by rwa [←dist_eq_norm,dist_comm]
  have E := carry rp kp lp diff ne B H L
  have A := E.trans (log_le_log (norm_pos_iff.mpr (ne _
    (mem_ball_zero_iff.mpr (L.trans_le (div_le_self rp.le (by linarith)))))) (lower _))
  rw [add_sub_cancel] at A
  change mass g (S.r n*w) / S.L n < 1/4 at wr
  rw [div_lt_iff₀ lp] at wr
  unfold mass at wr
  linarith

end Blowup
end Transfer
end KiwiLean.R406
