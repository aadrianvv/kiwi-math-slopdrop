import KiwiLean.R404.DriveAdaptive
import KiwiLean.R404.DriveMerge

/-! The compensated identity tends to one uniformly over varying
positions, domains and predictable frequencies of bounded magnitude. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, Plan (U n) (ε n) K A M b) (ap : 0 ≤ A)
    (ep : ∀ n, 0 < ε n) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (T : ℝ) (f : ∀ n, ℕ → (P n).pos → ℝ)

include ap ep tiny in
theorem compensated {L : ℝ} (lp : 0 ≤ L) (sm : ∀ n j y, |f n j y| ≤ L) :
    Tendsto (fun n => ∫ ω, run (P n) T (f n) (U n).ncard (P n).first ω ∂crit)
      atTop (𝓝 1) := by
  obtain ⟨C,t,tp,test⟩ := uniform_control lp ap
  have lim : Tendsto (fun n => charge L C * mesh (ε n) * reserve L T 0) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (tiny.const_mul (charge L C)).mul_const (reserve L T 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [tiny.eventually (gt_mem_nhds tp)] with n en
  exact start (P n) T (f n) (test _ (ep n) en.le) (sm n)

include ap ep tiny in
theorem weighted_limit (sm : ∀ n j y, |f n j y| ≤ 1) (t : ℝ) :
    Tendsto (fun n => ∫ ω, factor t (sample (P n) T (f n) ω).1
      (sample (P n) T (f n) ω).2 ∂crit) atTop (𝓝 1) := by
  have a := compensated P ap ep tiny T (fun n j y => t * f n j y)
    (abs_nonneg t) (fun n j y => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (sm n j y))
  simp_rw [encoded] at a
  exact a

#print axioms weighted_limit

end
end KiwiLean.R404.Triangular.Drive
