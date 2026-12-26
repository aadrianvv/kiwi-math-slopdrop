import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.BorelCaratheodory

/-! Compactness for holomorphic functions on the open unit disk.
All limits are taken along a single ultrafilter. Cauchy estimates upgrade
pointwise compactness to local uniform convergence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Scaling

def LocallyBounded (u : Filter ℝ) (F : ℝ → ℂ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ, 0 < M ∧
    ∀ᶠ n in u, ∀ z ∈ ball (0:ℂ) r, ‖F n z‖ ≤ M

variable {F : ℝ → ℂ → ℂ} {u : Filter ℝ}

theorem LocallyBounded.derivative (h : LocallyBounded u F)
    (diff : ∀ᶠ n in u, DifferentiableOn ℂ (F n) (ball 0 1))
    {r : ℝ} (rp : 0 < r) (rl : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in u, ∀ z ∈ ball (0:ℂ) r, ‖deriv (F n) z‖ ≤ C := by
  obtain ⟨R,hR,Rl⟩ := exists_between rl
  obtain ⟨M,mp,B⟩ := h R (rp.trans hR) Rl
  have pos := sub_pos.mpr hR
  refine ⟨M/(R-r),by positivity,?_⟩
  filter_upwards [B,diff] with n hn dn
  intro z hz
  have inc : closedBall z (R-r) ⊆ ball (0:ℂ) R := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle w z 0]
  have C : DiffContOnCl ℂ (F n) (ball z (R-r)) :=
    (dn.mono (closure_ball_subset_closedBall.trans
      (inc.trans (ball_subset_ball Rl.le)))).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pos C
    (fun w hw => hn w (inc (sphere_subset_closedBall hw)))

theorem LocallyBounded.uniform [u.NeBot] (h : LocallyBounded u F)
    (diff : ∀ᶠ n in u, DifferentiableOn ℂ (F n) (ball 0 1))
    {f : ℂ → ℂ} (lim : ∀ z ∈ ball (0:ℂ) 1, Tendsto (fun n => F n z) u (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f u (ball 0 1) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε ep x hx
  obtain ⟨r,xr,rl⟩ := exists_between (mem_ball.mp hx)
  obtain ⟨C,cp,D⟩ := h.derivative diff (dist_nonneg.trans_lt xr) rl
  have L : ∀ᶠ n in u, ∀ y ∈ ball (0:ℂ) r, dist (F n y) (F n x) ≤ C * dist y x := by
    filter_upwards [D,diff] with n hn dn
    intro y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => dn.differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball rl.le hz))) hn (mem_ball.mpr xr) hy
  refine ⟨ball 0 r ∩ ball x (ε/3/C),mem_nhdsWithin_of_mem_nhds
    (inter_mem (isOpen_ball.mem_nhds (mem_ball.mpr xr)) (ball_mem_nhds x (by positivity))),?_⟩
  filter_upwards [L,(lim x hx).eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity))]
    with n hn nx
  intro y hy
  obtain ⟨yr,yx⟩ := hy
  have P := le_of_tendsto
    ((lim y (ball_subset_ball rl.le yr)).dist (lim x hx)) (L.mono fun m hm => hm y yr)
  have J := (dist_triangle (f y) (f x) (F n y)).trans
    (add_le_add_right (dist_triangle (f x) (F n x) (F n y)) _)
  have X := (lt_div_iff₀ cp).mp (mem_ball.mp yx)
  have U := mem_ball.mp nx
  rw [dist_comm (f x) (F n x),dist_comm (F n x) (F n y)] at J
  linarith [hn y yr]

theorem disk_limit (u : Ultrafilter ℝ) (h : LocallyBounded (u : Filter ℝ) F)
    (diff : ∀ᶠ n in (u : Filter ℝ), DifferentiableOn ℂ (F n) (ball 0 1)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      ∀ z ∈ ball (0:ℂ) 1, Tendsto (fun n => F n z) (u : Filter ℝ) (𝓝 (f z)) := by
  have P (z : ℂ) : ∃ w, z ∈ ball (0:ℂ) 1 →
      Tendsto (fun n => F n z) (u : Filter ℝ) (𝓝 w) := by
    by_cases hz : z ∈ ball (0:ℂ) 1
    · obtain ⟨r,zr,rl⟩ := exists_between (mem_ball.mp hz)
      obtain ⟨M,_,B⟩ := h r (dist_nonneg.trans_lt zr) rl
      have m : closedBall (0:ℂ) M ∈ u.map (fun n => F n z) :=
        B.mono fun n hn => mem_closedBall_zero_iff.mpr (hn z (mem_ball.mpr zr))
      obtain ⟨w,_,W⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ m
      exact ⟨w,fun _ => W⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose f H using P
  exact ⟨f,(h.uniform diff H).differentiableOn diff isOpen_ball,H⟩

end Scaling
end KiwiLean.R406
