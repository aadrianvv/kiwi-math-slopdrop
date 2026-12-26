import KiwiLean.R406.BroadFrame

/-! A fixed nonreal point sees a positive fraction of the maximum.
This supplies an anchor for compactness of the logarithms. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Transfer
namespace Frame

variable {g : ℂ → ℂ} {a : ℝ} (S : Frame g a)
include S

lemma local_chart {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ (f : ℂ → ℂ) (δ : ℝ), 0 < δ ∧ Differentiable ℂ f ∧
      (∀ w, ‖g w‖ ≤ 1 + ‖f w‖) ∧ (∀ w, ‖f w‖ ≤ 1 + ‖g w‖) ∧
      ∀ w ∈ ball z δ, ∀ r : ℝ, 0 < r → f (r*w) ≠ 0 := by
  rcases lt_or_ge z.re 1 with h|h
  · have H := isOpen_lt Complex.continuous_re continuous_norm
    obtain ⟨δ,dp,D⟩ := Metric.mem_nhds_iff.mp
      (H.mem_nhds (show z ∈ {w : ℂ | w.re < ‖w‖} from h.trans_eq hz.symm))
    refine ⟨g,δ,dp,S.entire,fun _ => le_add_of_nonneg_left zero_le_one,
      fun _ => le_add_of_nonneg_left zero_le_one,fun w hw r rp e => ?_⟩
    obtain ⟨x,xp,hx⟩ := S.axis _ e
    have K := mul_lt_mul_of_pos_left (show w.re < ‖w‖ from D hw) rp
    have E : ‖(r:ℂ)*w‖ = ((r:ℂ)*w).re := by
      rw [hx,Complex.norm_real,norm_eq_abs,abs_of_nonneg xp,Complex.ofReal_re]
    rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos rp,Complex.re_ofReal_mul] at E
    exact K.ne E.symm
  have H := isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re
  obtain ⟨δ,dp,D⟩ := Metric.mem_nhds_iff.mp
    (H.mem_nhds (show z ∈ {w : ℂ | 0 < w.re} from by change 0 < z.re; linarith))
  refine ⟨fun x => 1-g x,δ,dp,differentiable_const _ |>.sub S.entire,
    fun w => ?_,fun w => ?_,fun w hw r rp e => ?_⟩
  · have U := norm_sub_le (1:ℂ) (1-g w)
    simpa using U
  · simpa only [norm_one] using norm_sub_le (1:ℂ) (g w)
  have E := (S.angle.pair (S.pair _ (sub_eq_zero.mp e).symm)).2
  rw [Complex.re_ofReal_mul] at E
  exact E.not_gt (mul_pos rp (D hw))

lemma direction {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ z, ‖z‖ = 1 ∧ Tendsto S.dir (u : Filter ℝ) (𝓝 z) := by
  have K : sphere (0:ℂ) 1 ∈ u.map S.dir :=
    (S.peak.filter_mono hu).mono fun _ h => mem_sphere_zero_iff_norm.mpr h.1
  obtain ⟨z,hz,H⟩ := (isCompact_sphere _ _).ultrafilter_le_nhds' _ K
  exact ⟨z,mem_sphere_zero_iff_norm.mp hz,H⟩

theorem retain {u : Ultrafilter ℝ} (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ w : ℂ, w.im ≠ 0 ∧ ∀ᶠ n in (u : Filter ℝ),
      1/8 ≤ log ‖g (S.r n*w)‖ / S.L n := by
  obtain ⟨z,hz,T⟩ := S.direction hu
  obtain ⟨f,δ,dp,D,upper,lower,N⟩ := S.local_chart hz
  let R := δ/2
  have rp : 0 < R := half_pos dp
  obtain ⟨K,kp,hK⟩ := S.bounded (1+R) (by positivity)
  have ep : 0 < R/(8*K+1) := by positivity
  obtain ⟨w,nw,hw⟩ := nonreal_near z ep
  refine ⟨w,nw,?_⟩
  have X : ∀ᶠ n in (u : Filter ℝ), dist (S.dir n) w < R/(8*K+1) :=
    (T.dist tendsto_const_nhds).eventually (gt_mem_nhds hw)
  have K₀ := (S.rad.eventually (eventually_gt_atTop 0)).filter_mono hu
  have K₁ := (S.big.eventually (eventually_gt_atTop 0)).filter_mono hu
  have K₂ := (S.big.eventually (eventually_gt_atTop (8*log 3))).filter_mono hu
  have K₃ := (hK.and S.peak).filter_mono hu
  have K₄ := T.eventually (ball_mem_nhds z rp)
  filter_upwards [X,K₄,K₀,K₁,K₂,K₃] with n dx dz rp' lp hp mm
  obtain ⟨mn,cn⟩ := mm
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
    exact central_high (upper _) (by rw [cn.2];linarith)
  have L : ‖w-S.dir n‖ < R/(8*K+1) := by rwa [←dist_eq_norm,dist_comm]
  have E := carry rp kp lp diff ne B H L
  have A := E.trans (log_le_log (norm_pos_iff.mpr (ne _
    (mem_ball_zero_iff.mpr (L.trans_le (div_le_self rp.le (by linarith)))))) (lower _))
  rw [add_sub_cancel] at A
  change S.L n / 4 ≤ mass g (S.r n*w) at A
  have P := central_high (g := g) (f := g) (z := S.r n*w)
    (le_add_of_nonneg_left zero_le_one) (by linarith)
  rw [le_div_iff₀ lp]
  linarith


end Frame
end Transfer
end KiwiLean.R406
