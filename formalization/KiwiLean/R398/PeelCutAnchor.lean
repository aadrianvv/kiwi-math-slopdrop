import KiwiLean.R398.PeelLocalChart

/-!
# An anchor with an escape bottleneck

The center at depth εh has physical clearance d. The entire inner
half-ball maps inside the selected crosscut. If any trajectory
confined to the larger physical neighborhood can reach the crosscut,
all its possible crossings are in one small deterministic ball far
from the anchor.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Crosscut

def tolerance (K : ℕ) : ℝ := 1/(1000*(K:ℝ))
def epsilon (η : ℝ) := factor η * exp (-1024) / 4
def buffer (K : ℕ) := epsilon (tolerance K)
def anchor (b : ℂ) (h : ℝ) (K : ℕ) := ((1-buffer K*h : ℝ):ℂ)*b

theorem tolerance_pos {K : ℕ} (kp : 1 ≤ K) : 0 < tolerance K := by
  have pos : 0 < (K:ℝ) := by exact_mod_cast kp
  unfold tolerance
  positivity

theorem tolerance_le {K : ℕ} (kp : 1 ≤ K) : tolerance K ≤ 1/1000 := by
  have pos : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [pos])

theorem buffer_pos (K : ℕ) : 0 < buffer K :=
  div_pos (mul_pos (factor_pos _) (exp_pos _)) (by norm_num)

theorem buffer_le (K : ℕ) : buffer K ≤ 1/32 := by
  have le : exp (-1024) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  unfold buffer epsilon
  linarith only [mul_le_mul (factor_le (tolerance K)) le (exp_pos _).le (by norm_num)]

theorem anchor_norm {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hs : h ≤ 1) (K : ℕ) :
    ‖anchor b h K‖ = 1-buffer K*h := by
  have le := mul_le_mul_of_nonneg_left hs (buffer_pos K).le
  rw [anchor,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [le,buffer_le K])]

theorem anchor_in {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1) (K : ℕ) :
    anchor b h K ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right,anchor_norm unit hs]
  exact sub_lt_self _ (mul_pos (buffer_pos K) hp)

theorem anchor_dist {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (K : ℕ) :
    dist (anchor b h K) b = buffer K*h := by
  rw [dist_comm,dist_eq_norm,anchor,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,
    sub_sub_cancel,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (buffer_pos K) hp)]

theorem buffer_cancel (K : ℕ) (h : ℝ) :
    exp 1024 * (buffer K*h) = factor (tolerance K)*h/4 := by
  rw [buffer,epsilon,exp_neg]
  field_simp

end Crosscut

open Crosscut

namespace DiskMap

variable {V : Set Site} (D : DiskMap V)

theorem anchor_depth {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1) (K : ℕ) :
    D.depth (D.map (anchor b h K)) = buffer K*h := by
  rw [depth,D.left (ball_subset_closedBall (anchor_in unit hp hs K)),anchor_norm unit hs,
    sub_sub_cancel]

theorem anchor_clearance {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1) (K : ℕ) :
    radius V / 1024 * (buffer K*h) ^ (1024:ℝ) ≤ clearance V (D.map (anchor b h K)) := by
  have le := D.clearance_lower (D.into (anchor_in unit hp hs K))
  rwa [D.anchor_depth unit hp hs] at le

theorem anchor_half {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1) (K : ℕ)
    {w : ℂ} (near : dist w (D.map (anchor b h K)) ≤ clearance V (D.map (anchor b h K))/2) :
    dist (D.project w) b < factor (tolerance K)*h := by
  have inside := anchor_in unit hp hs K
  have le := D.project_half unit (D.into inside) near
  rw [D.left (ball_subset_closedBall inside),anchor_dist unit hp,buffer_cancel] at le
  exact le.trans_lt (by linarith only [mul_pos (factor_pos (tolerance K)) hp])

theorem anchor_cut {b : ℂ} (unit : ‖b‖ = 1) {h : ℝ} (hp : 0 < h) (hs : h ≤ 1)
    {K : ℕ} (kp : 1 ≤ K) {z : ℂ} (base : z = D.map (anchor b h K))
    {d : ℝ} (depth : d = clearance V z) :
    ∃ l ∈ Ioo (factor (tolerance K)*h) (h/8), ∃ q : ℂ,
      ∀ a ∈ tileRegion V, dist (D.project a) b = l → dist a z ≤ 8*d →
        d/2 < dist q z ∧ dist a q < tolerance K*d := by
  have dp : 0 < d := by rw [depth,base];exact D.clearance_pos (D.into (anchor_in unit hp hs K))
  obtain ⟨l,hl,cut⟩ := D.narrow_crosscut unit z dp hp (tolerance_pos kp)
    ((tolerance_le kp).trans (by norm_num))
  refine ⟨l,hl,?_⟩
  by_cases hit : ∃ q ∈ tileRegion V, dist (D.project q) b = l ∧ dist q z ≤ 8*d
  · obtain ⟨q,hq,eq,le⟩ := hit
    have far : d/2 < dist q z := by
      by_contra! near
      rw [depth,base] at near
      exact hl.1.not_ge (eq ▸ (D.anchor_half unit hp hs K near).le)
    exact ⟨q,fun a ha ea _ => ⟨far,cut q hq eq le a ha ea⟩⟩
  · exact ⟨z,fun a ha ea le => False.elim (hit ⟨a,ha,ea,le⟩)⟩

end DiskMap
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
