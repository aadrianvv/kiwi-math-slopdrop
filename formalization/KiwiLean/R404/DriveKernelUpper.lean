import KiwiLean.R404.DriveKernel
import KiwiLean.R404.DriveInverse
import KiwiLean.R404.DriveCore
import KiwiLean.R404.DriveUniform

/-! An open connected neighborhood of zero surviving in the physical
cores on all compact subsets necessarily lies in the reverse Loewner image. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (ω : ℕ → Config)

theorem maximal_image {a : ℝ → ℝ} {T : ℝ} (dom : ∀ n, Domain (U n))
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn
      (fun n => back (P n) (ω n) 0 (U n).ncard) (flow a T) atTop (closedBall 0 r))
    {D : Set ℂ} (openD : IsOpen D) (connected : IsPreconnected D)
    (base : (0:ℂ) ∈ D) (covered : Exhausts (fun n => actualCore (P n) (ω n)) D) :
    D ⊆ flow a T '' ball 0 1 := by
  let X := fun n => chart (P n) (ω n) 0
  let Y := fun n => chart (P n) (ω n) (U n).ncard
  have sub := fun n => nested (P n) (ω n) (Nat.zero_le (U n).ncard)
  have incl (n : ℕ) : actualCore (P n) (ω n) ⊆ (X n).change (Y n) '' ball 0 1 :=
    upper (P n) (dom n) (ω n)
  apply kernel_upper
    (fun n => ((X n).smooth (Y n) (sub n)).1.continuousOn) lim
    (fun n => unroll_zero (X n) (Y n))
    (fun n => (unroll_smooth _ _ (sub n)).mono (incl n))
    (fun n _ m => unroll_maps _ _ (sub n) (incl n m))
    _ openD connected base covered
  intro n x hx
  obtain ⟨z,hz,rfl⟩ := incl n hx
  rw [unroll_inverse _ _ (sub n) hz]

end ChartPlan
#print axioms ChartPlan.maximal_image

end
end KiwiLean.R404.Triangular.Drive
