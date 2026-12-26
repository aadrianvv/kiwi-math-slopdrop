import KiwiLean.R404.DriveAlarm
import KiwiLean.R404.DriveSkipped

/-! An explicit deterministic approximation of the terminal
discount by the first-passage functional of a comparison path.
Only the outer-layer discrepancy and the time cutoff remain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

namespace ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (ω : Config)

def discount := exp (-clock P ω U.ncard)

theorem alarm_fit (fin : U.Finite) {a f : ℝ → ℝ} {d T r : ℝ}
    (h : Tracks P ω a f d T r) (dr : d ≤ r) (rp : 0 ≤ r)
    (er : ε ≤ r) (cut : T < log (radius U)/2) :
    |alarmDiscount a f T r - discount P ω| ≤ skipped P.toPlan (3*r) ω + exp (-T) := by
  let S := insert 0 ((fun t => exp (-t)) '' arrivals a f T r)
  have zero : (0:ℝ) ∈ S := mem_insert _ _
  have bound : exp (-clock P ω (layerHit P.toPlan (3*r) ω)) ∈ upperBounds S := by
    intro x hx
    rcases hx with rfl|⟨t,mem,rfl⟩
    · exact (exp_pos _).le
    exact exp_le_exp.mpr (neg_le_neg (before_arrival P ω h dr rp mem))
  have bdd : BddAbove S := ⟨_,bound⟩
  have up : alarmDiscount a f T r ≤ exp (-clock P ω (layerHit P.toPlan (3*r) ω)) :=
    csSup_le ⟨_,zero⟩ bound
  have lo : discount P ω ≤ alarmDiscount a f T r + exp (-T) := by
    rcases le_total (clock P ω U.ncard) T with early|late
    · have mem := by_terminal P ω h fin dr er cut early
      have price : exp (-clock P ω (layerHit P.toPlan d ω)) ≤ alarmDiscount a f T r :=
        le_csSup bdd (mem_insert_of_mem _ (mem_image_of_mem _ mem))
      exact (exp_le_exp.mpr (neg_le_neg (clock_mono P ω
        (hit_bound P.toPlan d ω)))).trans (price.trans (le_add_of_nonneg_right (exp_pos _).le))
    exact le_add_of_nonneg_of_le (le_csSup bdd zero) (exp_le_exp.mpr (neg_le_neg late))
  apply abs_le.mpr
  constructor
  · linarith only [lo,skipped_nonneg P.toPlan (3*r) ω]
  unfold skipped discount
  unfold clock at up ⊢
  linarith only [up,exp_pos (-T)]

end ChartPlan
#print axioms ChartPlan.alarm_fit

end
end KiwiLean.R404.Triangular.Drive
