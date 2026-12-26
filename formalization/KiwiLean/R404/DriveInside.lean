import KiwiLean.R404.DriveSecure
import KiwiLean.R404.DriveUniform

/-! Under converging driver samples, every compact subdisk of the
limiting Loewner image is eventually inside the actual core on
successful terminal histories. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config)

theorem inside {a : ℝ → ℝ} {T : ℝ} (ca : Continuous a)
    (tiny : Tendsto ε atTop (𝓝 0)) (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (target : Tendsto (fun n => clock (P n) (ω n) (U n).ncard) atTop (𝓝 T))
    (drivers : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ j < (U n).ncard,
      |a (clock (P n) (ω n) j) - start (P n) (ω n) j| ≤ e)
    (good : ∀ᶠ n in atTop, shielded (P n) (ω n)) {r : ℝ} (rp : 0 ≤ r) (rs : r < 1) :
    ∀ᶠ n in atTop, flow a T '' closedBall 0 r ⊆ actualCore (P n) (ω n) := by
  obtain ⟨s,gap,sm⟩ := exists_between rs
  have sp := rp.trans_lt gap
  have mesh_lim : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have lim := conformal_limit P ω (fun n => (U n).ncard) ca mesh_lim target drivers
    (fun _ => le_rfl) rs
  have m := margin_pos (Real.exp_pos (-(T+1))) sp gap
  have scale : Tendsto (fun n => 1-3*ε n^(1/2:ℝ)) atTop (𝓝 1) := by
    simp_rw [← Real.sqrt_eq_rpow]
    simpa using (tiny.sqrt.const_mul 3).const_sub 1
  filter_upwards [good,target.eventually_lt_const (show T < T+1 by linarith),
    (Real.tendsto_log_atTop.comp large).eventually (eventually_gt_atTop (2*(T+1))),
    scale.eventually_const_lt sm,Metric.tendstoUniformlyOn_iff.mp lim _ m]
      with n h l g b fit
  change 2*(T+1) < log (radius (U n)) at g
  rintro _ ⟨z,hz,rfl⟩
  have zle := mem_closedBall_zero_iff.mp hz
  exact secure (P n) (ω n) sp gap sm.le b.le h l.le (by linarith only [g]) zle
    (mem_ball.mpr (fit z hz))

end ChartPlan
#print axioms ChartPlan.inside

end
end KiwiLean.R404.Triangular.Drive
