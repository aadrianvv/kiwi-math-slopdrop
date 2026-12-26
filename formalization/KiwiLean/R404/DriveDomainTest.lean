import KiwiLean.R404.DrivePercolation
import KiwiLean.R404.DriveReadout

/-! Kernel-continuous tests of the actual component.
A positive limiting discount fixes a bounded
horizon on which uniform stopped-driver convergence suffices. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

structure DomainTest (G : Set ℂ → ℝ) : Prop where
  unit : ∀ D, G D ∈ Icc (0:ℝ) 1
  kernel : ∀ A D, CoreLimit A D → Tendsto (fun n => G (A n)) atTop (𝓝 (G D))

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def coveredAt :=
  clock P ω U.ncard < log (radius U)/2 →
    back P ω 0 U.ncard '' ball 0 (1-3*ε^(1/2:ℝ)) ⊆ actualCore P ω

def valueAt (G : Set ℂ → ℝ) := G (actualCore P ω)

theorem valueAt_bounds {G : Set ℂ → ℝ} (g : DomainTest G) :
    valueAt P ω G ∈ Icc (0:ℝ) 1 := g.unit _

theorem valueAt_local (G : Set ℂ → ℝ) : Reads U (fun ν => valueAt P ν G) := by
  intro ν ξ he
  simp only [valueAt,actualCore]
  rw [core_local he]

end ChartPlan
namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config)

theorem evaluate {G : Set ℂ → ℝ} (g : DomainTest G)
    (dom : ∀ n, Domain (U n)) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (safe : ∀ n, coveredAt (P n) (ω n))
    {d L : ℝ} (dp : 0 < d) (late : -log d < L)
    (target : Tendsto (fun n => discount (P n) (ω n)) atTop (𝓝 d))
    {a : ℝ → ℝ} (ca : Continuous a)
    (lim : TendstoUniformlyOn (fun n => stopped (P n) (ω n)) a atTop (Icc 0 L)) :
    Tendsto (fun n => valueAt (P n) (ω n) G) atTop
      (𝓝 (G (flow a (-log d) '' ball 0 1))) := by
  have stop : Tendsto (fun n => clock (P n) (ω n) (U n).ncard) atTop (𝓝 (-log d)) := by
    simpa [discount] using (target.log dp.ne').neg
  have driver (e : ℝ) (ep : 0 < e) :
      ∀ᶠ n in atTop, ∀ j < (U n).ncard,
        |a (clock (P n) (ω n) j) - start (P n) (ω n) j| ≤ e := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim e ep,
      stop.eventually_lt_const late] with n good short j hj
    have le := clock_mono (P n) (ω n) hj.le
    have base := (clock_zero (P n) (ω n)).symm.trans_le (clock_mono (P n) (ω n) (Nat.zero_le j))
    have step := good _ (show clock (P n) (ω n) j ∈ Icc 0 L from ⟨base,le.trans short.le⟩)
    rw [Real.dist_eq,stopped,min_eq_left le] at step
    exact step.le
  have mesh_lim : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have back_lim (r : ℝ) (rs : r < 1) := conformal_limit P ω (fun n => (U n).ncard)
    ca mesh_lim stop driver (fun _ => le_rfl) rs
  exact g.kernel _ _ (kernel_limit P ω dom back_lim tiny large stop (.of_forall safe))

end ChartPlan
#print axioms ChartPlan.evaluate

end
end KiwiLean.R404.Triangular.Drive
