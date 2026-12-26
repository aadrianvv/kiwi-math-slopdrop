import KiwiLean.R404.DriveFlow
import KiwiLean.R404.DriveCompare

/-! Changing the terminal clock costs only the resulting time difference
on compact horizons, uniformly in the initial and final lattice domains. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def error (d T t u ρ : ℝ) :=
  budget (4/d^2) (rate d u ρ) 0 t + 2/d*|T-t| *Real.exp (4/d^2*min t T)

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

theorem terminal {T d ρ : ℝ} {a : ℝ → ℝ} {z : ℂ}
    (tp : 0 ≤ T) (ca : Continuous a) (dp : 0 < d) (band : d ≤ 1-‖z‖)
    (fine : 2*mesh ε ≤ d) (rp : 0 ≤ ρ) {k : ℕ} (hk : k ≤ U.ncard)
    (near : ∀ j < k, ∀ x ∈ Icc (clock P ω j) (clock P ω (j+1)), |a x-start P ω j| ≤ ρ) :
    ‖back P ω 0 k z - flow a T z‖ ≤ error d T (clock P ω k) (mesh ε) ρ := by
  have sp := (clock_zero P ω).symm.trans_le (clock_mono P ω (Nat.zero_le k))
  have hz : ‖z‖ < 1 := by linarith
  have h := curve_solves sp hz ca.continuousOn
  have e := compare P ω h dp band fine rp hk le_rfl near 0 (Nat.zero_le k)
  rw [clock_zero,h.1,sub_self,norm_zero,sub_zero] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add e (flow_change h (curve_solves tp hz ca.continuousOn) sp tp dp band))

end ChartPlan
#print axioms ChartPlan.terminal

end
end KiwiLean.R404.Triangular.Drive
