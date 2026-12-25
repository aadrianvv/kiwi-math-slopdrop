import KiwiLean.R404.RingRoughChartGrowth
import KiwiLean.R404.RingCoreRadii
/-! # Common bound for normalized charts of rough domains. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Real KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398.Arm.Transform.Stop KiwiLean.R398.Arm.Transform.Stop.Cardy
open KiwiLean.R398.Arm.Transform.Stop.Peel

def normalizedMap {V : Set Site} (D : DiskMap V) (w : ℂ) := D.map w / (radius V : ℂ)

theorem normalized_bound {V : Set Site} (D : DiskMap V) {q : ℝ} (q1 : q < 1)
    {w : ℂ} (hw : ‖w‖ ≤ q) : ‖normalizedMap D w‖ ≤ coreBound q :=
  growth_at D.pos q1 hw (rough_growth D (hw.trans_lt q1))

#print axioms normalized_bound
end KiwiLean.R404.RingTransfer
