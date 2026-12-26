import KiwiLean.R406.BroadMapped

/-! A logarithmic limit cannot vanish at an interior direction away
from the three exceptional rays. Schottky propagates such a vanishing
to an open set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric Scaling

namespace Transfer

structure Main (g : ℂ → ℂ) (a : ℝ) extends Frame g a where
  u : Ultrafilter ℝ
  hu : (u : Filter ℝ) ≤ atTop
  P : ℂ → ℂ
  diff : DifferentiableOn ℂ P (strip π)
  lim : TendstoLocallyUniformlyOn (fun n z => log ‖value g (r n) z‖ / L n)
    (fun z => (P z).re) (u : Filter ℝ) (strip π)
  pos : ∃ z ∈ strip π, 0 < (P z).re

variable {g : ℂ → ℂ} {a : ℝ}

theorem Rays.main (S : Rays g a) : Nonempty (Main g a) := by
  obtain ⟨F⟩ := S.frame
  let u := Ultrafilter.of (atTop : Filter ℝ)
  have hu : (u : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨P,D,T,M⟩ := F.main_limit hu
  exact ⟨⟨F,u,hu,P,D,T,M⟩⟩

namespace Main
variable (S : Main g a)
include S

lemma nonzero {z : ℂ} (hz : z ∈ strip π) {s : ℝ} (sp : 0 < s) :
    value g s z ≠ 0 := by
  simpa only [value,slit_chart hz] using slit_nonzero S.axis sp (chart_mem hz)

lemma avoid {z : ℂ} (hz : z ∈ strip π) (off : |z.im| ≠ gap a)
    {s : ℝ} (sp : 0 < s) : value g s z ≠ 1 := by
  have H := abs_lt.mp (show |z.im| < π from hz)
  have b : ∃ θ : ℝ, -π < θ ∧ θ ≤ π ∧ rot θ = -(rot z.im) ∧ |θ| = π - |z.im| := by
    rcases le_or_gt z.im 0 with l|l
    · refine ⟨z.im+π,by linarith [pi_pos],by linarith,?_,?_⟩
      · rw [rot_add,rot_pi,mul_neg_one]
      rw [abs_of_nonneg (by linarith : 0 ≤ z.im+π),abs_of_nonpos l];ring
    refine ⟨z.im+-π,by linarith,by linarith [pi_pos],?_,?_⟩
    · rw [rot_add,rot_neg,rot_pi,map_neg,map_one,mul_neg_one]
    rw [abs_of_nonpos (by linarith : z.im+-π ≤ 0),abs_of_pos l];ring
  obtain ⟨θ,tlo,thi,te,ta⟩ := b
  have E : -(s:ℂ)*Complex.exp z = rot θ * (↑(s*exp z.re):ℂ) := by
    have B : Complex.exp z = rot z.im * (exp z.re:ℂ) := by
      rw [rot,Complex.ofReal_exp,←Complex.exp_add,add_comm,Complex.re_add_im]
    rw [B,te,Complex.ofReal_mul]
    ring
  intro h
  obtain ⟨t,tp,e⟩ := S.pair _ h
  rw [E] at e
  have P := S.angle.pos
  have L := S.angle.hi
  apply off
  unfold gap
  have K : |θ| = a := by
    rcases e with e|e
    · have C := Schottky.same_direction tp (mul_pos sp (exp_pos _)) e
      rw [←Schottky.rot_strict (by linarith [pi_pos]) L tlo thi C.symm,abs_of_pos P]
    have C := Schottky.same_direction tp (mul_pos sp (exp_pos _)) e
    rw [←Schottky.rot_strict (by linarith) (by linarith [pi_pos]) tlo thi C.symm,
      abs_neg,abs_of_pos P]
  linarith

lemma propagate {z : ℂ} (hz : z ∈ strip π) (off : |z.im| ≠ gap a) (zero : (S.P z).re = 0) :
    ∀ᶠ w in 𝓝 z, (S.P w).re = 0 := by
  have K : ∀ᶠ w in 𝓝 z, w ∈ strip π ∧ |w.im| ≠ gap a :=
    ((strip_open π).eventually_mem hz).and (Complex.continuous_im.abs.continuousAt.eventually_ne off)
  obtain ⟨R,rp,H⟩ := Metric.mem_nhds_iff.mp K
  let δ := R/2
  have dp := half_pos rp
  have ds := half_lt_self rp
  have T : Tendsto (fun n => Schottky.loss δ R * (2*π) / S.L n)
      (S.u : Filter ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (S.big.mono_left S.hu)
  have Z := S.lim.tendsto_at hz
  rw [zero] at Z
  filter_upwards [ball_mem_nhds z dp] with w hw
  have hw' := mem_ball.mp hw
  have L := S.lim.tendsto_at (H (ball_subset_ball ds.le hw)).1
  apply tendsto_nhds_unique L
  let v := w-z
  have V : ‖v‖ < δ := by rwa [dist_eq_norm] at hw'
  let B := (δ + ‖v‖) / (δ - ‖v‖)
  have Y := T.max (Z.abs.const_mul B)
  rw [abs_zero,mul_zero,max_self] at Y
  apply squeeze_zero_norm' _ Y
  apply Eventually.filter_mono S.hu
  filter_upwards [S.rad.eventually (eventually_gt_atTop 0),
    S.big.eventually (eventually_gt_atTop 0)] with n rn ln
  let f (y : ℂ) := value g (S.r n) (z+y)
  have df : DifferentiableOn ℂ f (ball 0 R) :=
    S.entire.comp_differentiableOn (((differentiableOn_const _).add differentiableOn_id).cexp.const_mul _)
  have ne (y : ℂ) (hy : y ∈ ball (0:ℂ) R) : f y ≠ 0 ∧ f y ≠ 1 := by
    have B := H (show z+y ∈ ball z R by
      rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,←mem_ball_zero_iff])
    exact ⟨S.nonzero B.1 rn,S.avoid B.1 B.2 rn⟩
  have E := Schottky.sharp dp ds df ne V
  have G : f 0 = value g (S.r n) z := by simp [f]
  have F : f v = value g (S.r n) w := by simp [f,v]
  rw [G,F] at E
  simp only [Schottky.height,abs_div,abs_of_pos two_pi_pos] at E
  rw [norm_eq_abs,abs_div,abs_of_pos ln,abs_div,abs_of_pos ln,←mul_div_assoc,
    max_div_div_right ln.le]
  apply div_le_div_of_nonneg_right _ ln.le
  rw [←mul_div_assoc] at E
  exact (div_le_div_iff_of_pos_right two_pi_pos).mp (by rwa [←max_div_div_right two_pi_pos.le,
    mul_div_cancel_right₀ _ two_pi_pos.ne'])

lemma no_zero {z : ℂ} (hz : z ∈ strip π) (off : |z.im| ≠ gap a) :
    (S.P z).re ≠ 0 := by
  intro zero
  obtain ⟨w,hw,hp⟩ := S.pos
  have H := const_of_real (strip_open π) (strip_convex π) S.diff hz
    (S.propagate hz off zero) w hw
  rw [H,zero] at hp
  exact lt_irrefl _ hp

end Main
end Transfer
end KiwiLean.R406
