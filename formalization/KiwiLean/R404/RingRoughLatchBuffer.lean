import KiwiLean.R404.RingRoughLatchHalf

/-! On every active patch, membership in the terminals and in both
rectangle parts is constant throughout a macroscopic buffer.
The constants stabilize with the mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch) {v : Quadrant} {m : ℕ} {B : ℝ} {i : L.Label m}

def Active (v : Quadrant) (m : ℕ) (i : L.Label m) :=
  ∀ᶠ n in atTop, L.enabled v m n i

theorem protected_levels (frames : ∀ᶠ n in atTop, L.frame v B m n) (act : L.Active v m i) :
    ∀ᶠ n in atTop,
      offLevels (R.walls n) (L.point v m n i).1 (buffer m n) ∧
      offLevels (R.walls n) (L.point v m n i).2 (buffer m n) := by
  filter_upwards [frames,act] with n F a
  exact cross_clear_limited (T:=fun _ => R.walls n)
    (U:=elbowExtra (fun _ => R.walls n) (R.c n) v (radius m n))
    (base:=fun _ => baseLine L.y n) (r:=railRadius m n)
    (fun _ _ h => Finset.mem_insert_of_mem h) F.clear i a.2

theorem occupied (frames : ∀ᶠ n in atTop, L.frame v B m n)
    (clr : Clear R v m) (act : L.Active v m i) (s : Bool) {d : Tile} (hd : d ∈ R.stack) :
    ∃ P Q : Prop, ∀ᶠ n in atTop, ∀ x ∈ boxAround (L.point v m n i) (buffer m n),
      (x ∈ (d n).sites ↔ P) ∧ (x ∈ piece R.w R.c (mask v s) n ↔ Q) := by
  obtain ⟨P,old⟩ := L.point_locked clr i hd
  obtain ⟨Q,side⟩ := L.side_locked clr i s
  refine ⟨P,Q,?_⟩
  filter_upwards [old,side,act,L.protected_levels frames act] with n mem cut a ok x hx
  have stable {D} (f : FixedBy (R.walls n) (R.walls n) D) :
      x ∈ D ↔ L.point v m n i ∈ D :=
    stable_tile (z:=L.point v m n i) f ok.1 ok.2 hx
  refine ⟨(stable (fixed_margin hd n)).trans mem,?_⟩
  rw [R.mask_sites,elbow_rect_sites,Set.mem_inter_iff,
    stable (R.window_fixed n),stable (R.side_fixed v s n)]
  exact (and_iff_right a.1.1).trans cut

theorem patch_small (frames : ∀ᶠ n in atTop, L.frame v B m n) :
    ∀ᶠ n in atTop, 2 * railRadius m n ≤ buffer m n := by
  filter_upwards [frames] with n F
  have le : railRadius m n + 2 ≤ cellsAt (meshRadius n) (1/(m:ℝ)) := F.scale
  unfold buffer railWidth
  omega

#print axioms occupied
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
