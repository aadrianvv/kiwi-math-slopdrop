import KiwiLean.R404.DriveDomainTest

/-! Kernel convergence at an arbitrary sequence of intermediate
stages, for any sets between the two chart images. Only the
driver values through the designated stages have to converge. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config) (k : ℕ → ℕ)
    (Z : ℕ → Set ℂ)

theorem maximal {a : ℝ → ℝ} {T : ℝ}
    (incl : ∀ n, Z n ⊆ (P n).back (ω n) 0 (k n) '' ball 0 1)
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn
      (fun n => (P n).back (ω n) 0 (k n)) (flow a T) atTop (closedBall 0 r))
    {D : Set ℂ} (openD : IsOpen D) (connected : IsPreconnected D)
    (base : (0:ℂ) ∈ D) (covered : Exhausts Z D) :
    D ⊆ flow a T '' ball 0 1 := by
  let X := fun n => (P n).chart (ω n) 0
  let Y := fun n => (P n).chart (ω n) (k n)
  have sub := fun n => (P n).nested (ω n) (Nat.zero_le (k n))
  apply kernel_upper
    (fun n => ((X n).smooth (Y n) (sub n)).1.continuousOn) lim
    (fun n => unroll_zero (X n) (Y n))
    (fun n => (unroll_smooth _ _ (sub n)).mono (incl n))
    (fun n _ m => unroll_maps _ _ (sub n) (incl n m))
    _ openD connected base covered
  intro n x hx
  obtain ⟨z,hz,rfl⟩ := incl n hx
  exact congrArg ((X n).change (Y n)) (unroll_inverse (X n) (Y n) (sub n) hz)

theorem kernel {a : ℝ → ℝ} {T : ℝ} {δ : ℕ → ℝ}
    (inner : ∀ n, (P n).back (ω n) 0 (k n) '' ball 0 (1-δ n) ⊆ Z n)
    (outer : ∀ n, Z n ⊆ (P n).back (ω n) 0 (k n) '' ball 0 1)
    (small : Tendsto δ atTop (𝓝 0)) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (ca : Continuous a) (hk : ∀ n, k n ≤ (U n).ncard)
    (stop : Tendsto (fun n => (P n).clock (ω n) (k n)) atTop (𝓝 T))
    (driver : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ j < k n,
      |a ((P n).clock (ω n) j) - (P n).start (ω n) j| ≤ e) :
    CoreLimit Z (flow a T '' ball 0 1) := by
  let F := fun n => (P n).back (ω n) 0 (k n)
  have lim (r : ℝ) (rs : r < 1) := conformal_limit P ω k ca tiny stop driver hk rs
  let X := fun n => (P n).chart (ω n) 0
  let Y := fun n => (P n).chart (ω n) (k n)
  have sub := fun n => (P n).nested (ω n) (Nat.zero_le (k n))
  have diff (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 1) :=
    ((X n).smooth (Y n) (sub n)).1
  have inj (n : ℕ) : InjOn (F n) (ball 0 1) := change_inj (X n) (Y n) (sub n)
  have zero (n : ℕ) : F n 0 = 0 := (X n).change_zero (Y n)
  have base : ∀ᶠ n in atTop, Real.exp (-(T+1)) ≤ ‖deriv (F n) 0‖ := by
    filter_upwards [stop.eventually_lt_const (show T < T+1 by linarith)] with n hn
    unfold F
    rw [speed_at_zero,Real.exp_le_exp]
    exact neg_le_neg hn.le
  have cover (r : ℝ) (rs : r < 1) : ∀ᶠ n in atTop, F n '' ball 0 r ⊆ Z n := by
    filter_upwards [small.eventually_lt_const (sub_pos.mpr rs)] with n sm
    exact (image_mono (ball_subset_ball (le_sub_comm.mp sm.le))).trans (inner n)
  obtain ⟨o,c,z,h⟩ := interior_domain diff inj zero lim (Real.exp_pos _) base cover
  refine ⟨o,c,z,h,?_⟩
  intro l hl G op conn member safe
  have seq (r : ℝ) (rs : r < 1) :
      TendstoUniformlyOn (F ∘ l) (flow a T) atTop (closedBall 0 r) := by
    exact Metric.tendstoUniformlyOn_iff.mpr fun e ep =>
      hl.eventually (Metric.tendstoUniformlyOn_iff.mp (lim r rs) e ep)
  exact maximal (fun n => P (l n)) (ω ∘ l) (k ∘ l) (Z ∘ l) (fun n => outer (l n))
    seq op conn member safe

#print axioms kernel

end Shadow

end
end KiwiLean.R404.Triangular.Drive
