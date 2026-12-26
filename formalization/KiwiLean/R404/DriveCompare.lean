import KiwiLean.R404.DriveStep
import KiwiLean.R404.DriveLocalFlow
import KiwiLean.R404.DriveAccumulation

/-! A quantitative pathwise comparison with the reverse continuum flow.
All intermediate lattice domains are allowed, and the bound depends only
on the compact disk, clock horizon and local driver discrepancies. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem clock_zero : clock P ω 0 = 0 := by
  rw [clock,time,Plan.stage,P.starts]
  rfl

theorem clock_mono : Monotone (clock P ω) := time_mono _ _

theorem compare {T d ρ : ℝ} {a : ℝ → ℝ} {f : ℝ → ℂ} {z : ℂ}
    (h : Solves a T z f) (dp : 0 < d) (band : d ≤ 1-‖z‖) (fine : 2*mesh ε ≤ d)
    (rp : 0 ≤ ρ) {k : ℕ} (hk : k ≤ U.ncard) (kt : clock P ω k ≤ T)
    (near : ∀ j < k, ∀ x ∈ Icc (clock P ω j) (clock P ω (j+1)), |a x-start P ω j| ≤ ρ)
    (j : ℕ) (jk : j ≤ k) :
    ‖back P ω j k z - f (clock P ω j)‖ ≤
      budget (4/d^2) (rate d (mesh ε) ρ) ‖z-f (clock P ω k)‖ (clock P ω k-clock P ω j) := by
  have up : 0 ≤ mesh ε := by unfold mesh;positivity
  have zp : ‖z‖ < 1 := by linarith
  have cm := clock_mono P ω
  induction jk using Nat.decreasingInduction with
  | self =>
    rw [back,frame_id _ (P.charts P.first).unit zp]
    simp [budget]
  | of_succ j lt ih =>
    have sub := nested P ω lt
    have bw := band.trans (sub_le_sub_left
      (frame_contract (chart P ω (j+1)) (chart P ω k) (P.charts P.first).unit zp sub) 1)
    have l := action P ω j (lt.le.trans hk) dp bw fine
    have lo := (clock_zero P ω).symm.trans_le (cm (Nat.zero_le j))
    have st := cm (Nat.le_succ j)
    have hi := (cm lt).trans kt
    obtain ⟨step,tick⟩ := duration_bounds P ω j
    have r := flow_euler h dp band lo st hi fine tick up (near j lt)
    have right := band.trans (sub_le_sub_left (h.2 _ ⟨lo.trans st,hi⟩).1 1)
    have c := perturb dp step bw right l r
    rw [back,← frame_link _ (chart P ω (j+1)) _ (P.charts P.first).unit zp sub]
    refine c.trans ((add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl).trans ?_)
    have b : 0 ≤ rate d (mesh ε) ρ := by unfold rate;positivity
    have q := spend (by positivity : 0 ≤ 4/d^2) b (norm_nonneg (z-f (clock P ω k)))
      (sub_nonneg.mpr (cm lt)) step
    unfold inc at *
    rwa [sub_add_sub_cancel] at q

end ChartPlan
#print axioms ChartPlan.compare

end
end KiwiLean.R404.Triangular.Drive
