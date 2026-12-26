import KiwiLean.R404.RingRoughPaintFrame

/-! Readiness of the entire moving shell family. The radius is
chosen once for all marks and arbitrarily large gate subdivisions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {γ e δ a : ℝ} {k : ℕ} {y : Tuple k}

theorem shell_ready (gp : 0 < γ) (ep : 0 < e) (ap : 0 < a) (dp : 0 < δ)
    (ae : 3*a ≤ e) (small : δ ≤ a/2)
    (safe : ∀ j, SafeAxis γ e (y j)) (free : ∀ j, a ∉ badWidths γ e (y j))
    (ne : FacesApart γ δ (coords y))
    (off : ∀ j, FacesAvoid γ δ (coords y) (shellLevels γ e a (y j)))
    (clear : ∀ m : ℕ, 4 ≤ m → shellsClear e γ (2*δ) a y m) : ReadyShell e γ δ a y := by
  intro j
  filter_upwards [eventually_ge_atTop (4:ℕ)] with m mp idx pair valid
  obtain ⟨L,step,out,holes⟩ := frame_lines gp ep ap dp mp j (safe j) (free j) ne (off j)
  obtain ⟨p,q⟩ := step.sides (holes j) out idx
  exact exterior_ready holes (out.remove (holes j)) p q
    (shell_rich ap ae dp small mp (clear m mp) j idx pair valid)

theorem pick_width (gp : 0 < γ) (ep : 0 < e) (inj : Function.Injective y) :
    ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
      ∀ j, a ∉ badWidths γ e (y j) := by
  have sm := countable_iUnion (fun j => widths_countable γ e (y j))
  obtain ⟨a,ap,small,away,free,_⟩ := calibrated_ring_radii y inj ep gp _ sm
    (fun _ => ∅) (fun _ _ => countable_empty)
  exact ⟨a,ap,by linarith,away,fun j h => free (mem_iUnion.mpr ⟨j,h⟩)⟩

#print axioms shell_ready
#print axioms pick_width
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
