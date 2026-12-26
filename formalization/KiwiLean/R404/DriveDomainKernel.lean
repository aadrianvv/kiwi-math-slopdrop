import KiwiLean.R404.DriveImageDomain
import KiwiLean.R404.DriveKernelUpper
import KiwiLean.R404.DriveSecure

/-! Carathéodory kernel convergence for the actual percolation cores
on any convergent sequence of stopped driver samples outside the
explicitly priced small terminal exception. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def CoreLimit (A : ℕ → Set ℂ) (D : Set ℂ) : Prop :=
  IsOpen D ∧ IsPreconnected D ∧ 0 ∈ D ∧ Exhausts A D ∧
  ∀ l : ℕ → ℕ, Tendsto l atTop atTop → ∀ G : Set ℂ, IsOpen G → IsPreconnected G →
    0 ∈ G → Exhausts (A ∘ l) G → G ⊆ D

namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config)

theorem kernel_limit {a : ℝ → ℝ} {T : ℝ} (dom : ∀ n, Domain (U n))
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn
      (fun n => back (P n) (ω n) 0 (U n).ncard) (flow a T) atTop (closedBall 0 r))
    (tiny : Tendsto ε atTop (𝓝 0)) (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (target : Tendsto (fun n => clock (P n) (ω n) (U n).ncard) atTop (𝓝 T))
    (good : ∀ᶠ n in atTop, clock (P n) (ω n) (U n).ncard < log (radius (U n))/2 →
      back (P n) (ω n) 0 (U n).ncard '' ball 0 (1-3*ε n^(1/2:ℝ)) ⊆ actualCore (P n) (ω n)) :
    CoreLimit (fun n => actualCore (P n) (ω n)) (flow a T '' ball 0 1) := by
  let F := fun n => back (P n) (ω n) 0 (U n).ncard
  let X := fun n => chart (P n) (ω n) 0
  let Y := fun n => chart (P n) (ω n) (U n).ncard
  have sub := fun n => nested (P n) (ω n) (Nat.zero_le (U n).ncard)
  have diff (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 1) :=
    ((X n).smooth (Y n) (sub n)).1
  have inj (n : ℕ) : InjOn (F n) (ball 0 1) := change_inj (X n) (Y n) (sub n)
  have zero (n : ℕ) : F n 0 = 0 := (X n).change_zero (Y n)
  have late := target.eventually_lt_const (show T < T+1 by linarith)
  have base : ∀ᶠ n in atTop, Real.exp (-(T+1)) ≤ ‖deriv (F n) 0‖ := by
    filter_upwards [late] with n hn
    unfold F
    rw [speed_at_zero,Real.exp_le_exp]
    exact neg_le_neg hn.le
  have scale : Tendsto (fun n => 1-3*ε n^(1/2:ℝ)) atTop (𝓝 1) := by
    simp_rw [← Real.sqrt_eq_rpow]
    simpa using (tiny.sqrt.const_mul 3).const_sub 1
  have small (r : ℝ) (rs : r < 1) :
      ∀ᶠ n in atTop, F n '' ball 0 r ⊆ actualCore (P n) (ω n) := by
    filter_upwards [good,late,scale.eventually_const_lt rs,
      (Real.tendsto_log_atTop.comp large).eventually (eventually_gt_atTop (2*(T+1)))]
      with n h l b g
    change 2*(T+1) < log (radius (U n)) at g
    exact (image_mono (ball_subset_ball b.le)).trans
      (h (by linarith only [l,g]))
  obtain ⟨o,c,z,h⟩ := interior_domain diff inj zero lim (Real.exp_pos _) base small
  refine ⟨o,c,z,h,?_⟩
  intro l hl G op conn member safe
  have seq (r : ℝ) (rs : r < 1) :
      TendstoUniformlyOn (F ∘ l) (flow a T) atTop (closedBall 0 r) := by
    exact Metric.tendstoUniformlyOn_iff.mpr fun e ep =>
      hl.eventually (Metric.tendstoUniformlyOn_iff.mp (lim r rs) e ep)
  exact maximal_image (fun n => P (l n)) (ω ∘ l) (fun n => dom (l n)) seq op conn member safe

end ChartPlan
#print axioms ChartPlan.kernel_limit

end
end KiwiLean.R404.Triangular.Drive
