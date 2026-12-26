import KiwiLean.R033.ForwardInitialOverlap
import KiwiLean.R033.InitialFreshCap

/-! After the refresh the change in the field decays faster than the conditional safety margin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialReplace_difference (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    (sg : Bool) (z x : DyadicWorld F) (t : ℝ) :
    wallRead F h sg (initialReplace k z x) t =
      wallRead F h sg z t + wallRead F (firstDyadSite k) sg x t -
        wallRead F (firstDyadSite k) sg z t := by
  let e := fun i => cutSign sg (z i).1
  obtain ⟨eq,_,_⟩ := physical_split_clock F h e (cutClock k)
  rw [initialReplace_read F size,zeroInitial_low F size sg z]
  have ew : wallRead F h sg z t = _ := (eq t).symm
  rw [ew]
  unfold e
  ring

theorem initialLow_bound (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    {sg : Bool} {z : DyadicWorld F} {B : ℝ} (small : initialHeight F h k sg z ≤ B)
    {t : ℝ} (st : cutClock k ≤ t) :
    |wallRead F (firstDyadSite k) sg z t| ≤ B * exp (-(t-cutClock k)/2) := by
  rw [zeroInitial_low F size]
  exact ((physical_split_clock F h _ _).2.1 t st).trans
    (mul_le_mul_of_nonneg_right small (exp_pos _).le)

theorem initialLate_bound (F : FBM (1/2)) {h k : ℕ} (size : firstDyadSite k ≤ h)
    {sg : Bool} {z x : DyadicWorld F} {B D J δ : ℝ} (bp : 0 < B) (dp : 0 < D)
    (jp : 0 ≤ J) (margin : (B+D+1)*exp (-(1/4:ℝ)*J) ≤ δ)
    (fresh : initialHeight F (firstDyadSite k+2) k sg x ≤ B)
    (small : initialHeight F h k sg z ≤ D)
    {t : ℝ} (st : cutClock k + J ≤ t) (f : ℝ → ℝ)
    (shave : wallRead F h sg z t ≤ radialShave (cutClock k) (1/4) δ f t) :
    wallRead F h sg (initialReplace k z x) t ≤ f t := by
  have lt : cutClock k ≤ t := by linarith
  have lo := (abs_le.mp (initialLow_bound F size small lt)).1
  have hi := (abs_le.mp (initialLow_bound F (Nat.le_add_right _ _) fresh lt)).2
  have cost : (B+D)*exp (-(t-cutClock k)/2) ≤ δ*exp (-(1/4)*(t-cutClock k)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right margin (exp_pos _).le)
    rw [mul_assoc,←exp_add]
    exact mul_le_mul (by linarith) (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
  rw [radialShave,abs_of_nonneg (sub_nonneg.mpr lt)] at shave
  rw [initialReplace_difference F size]
  linarith only [lo,hi,cost,shave]

#print axioms initialLate_bound
end KiwiLean.R033
