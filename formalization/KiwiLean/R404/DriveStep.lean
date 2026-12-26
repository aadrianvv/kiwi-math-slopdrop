import KiwiLean.R404.DriveSample
import KiwiLean.R404.DriveRound

/-! The clocked lattice chain realizes the deterministic reverse Euler
scheme driven by the very same random lift as in the Gaussian limit. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def chart (j : ℕ) := P.charts (P.stage j ω)
def back (j k : ℕ) := frame (chart P ω j) (chart P ω k) (P.charts P.first).d
def clock (j : ℕ) := time P.toPlan ω j
def inc (j : ℕ) := clock P ω (j+1) - clock P ω j
def start (j : ℕ) := driver P.toPlan ω (clock P ω j)

theorem duration_bounds (j : ℕ) :
    0 ≤ inc P ω j ∧ inc P ω j ≤ 2*mesh ε^2 := by
  refine ⟨sub_nonneg.mpr (time_mono P.toPlan ω (Nat.le_succ j)),?_⟩
  unfold inc clock time
  rw [P.toPlan.step]
  cases P.rule (P.stage j ω) with
  | halt =>
    simp only [Decision.dest,sub_self]
    positivity
  | go _ r => exact (r.kinetic ω).jump.tick

theorem nested {j k : ℕ} (le : j ≤ k) :
    (P.view (P.stage k ω)).sites ⊆ (P.view (P.stage j ω)).sites := by
  induction k,le using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    rw [P.toPlan.step]
    exact ((P.rule _).subset ω).trans ih

theorem action (j : ℕ) (hj : j ≤ U.ncard) {z : ℂ} {d : ℝ} (dp : 0 < d)
    (band : d ≤ 1-‖z‖) (fine : 2*mesh ε ≤ d) :
    ‖back P ω j (j+1) z - (z - (inc P ω j:ℂ)*velocity (start P ω j) z)‖ ≤
      26*mesh ε/d^2 * inc P ω j := by
  have r := P.route (P.stage j ω) ω
  rw [← P.toPlan.step] at r
  exact r.euler (P.charts P.first).unit (sampled P ω j hj) dp band fine
    (by unfold mesh;positivity) (duration_bounds P ω j).2

end ChartPlan
#print axioms ChartPlan.action

end
end KiwiLean.R404.Triangular.Drive
