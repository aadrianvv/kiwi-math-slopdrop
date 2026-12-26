import KiwiLean.R404.RingRoughLatchStable

/-! Gate patches are long rectangular terminals and have no ties
with old levels at all. The original pivots therefore admit them
as replacement terminals without any extra rounding convention. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room
variable (R : Room)
def Port (d : Tile) := Terminal R.w d ∧ Offset d R.vertical ∧ Offset d R.horizontal

theorem source_port : R.Port R.p := ⟨R.src,R.pivot.1.left,R.pivot.2.left⟩
theorem target_port : R.Port R.q := ⟨R.dst,R.pivot.1.right,R.pivot.2.right⟩

namespace Latch
variable {R : Room} (L : R.Latch) {v : Quadrant} {m : ℕ}

theorem patch_rate (i : L.Label m) (v : Quadrant) : Rated (L.patch v m i) := by
  simp only [Rated,margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  have x := L.point_rate v i false
  have y := L.point_rate v i true
  have r := radius_slope m
  exact ⟨⟨_,(x.minus r).add (-1)⟩,⟨_,x.plus r⟩,⟨_,(y.minus r).add (-1)⟩,⟨_,y.plus r⟩⟩

theorem patch_off (clr : Clear R v m) (i : L.Label m) {t : ℝ} (ht : t ∈ grades R.stack) :
    ∀ f ∈ margins (L.patch v m i), grade f ≠ t := by
  have x := L.point_rate v i false
  have y := L.point_rate v i true
  have r := radius_slope m
  obtain ⟨_,a,b⟩ := clr.point_off i false ht
  obtain ⟨_,d,e⟩ := clr.point_off i true ht
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq]
  exact ⟨((x.minus r).add (-1)).grade_eq.trans_ne a,(x.plus r).grade_eq.trans_ne b,
    ((y.minus r).add (-1)).grade_eq.trans_ne d,(y.plus r).grade_eq.trans_ne e⟩

theorem large_radius (mp : 0 < m) : ∃ e : ℝ, 0 < e ∧
    ∀ᶠ n in atTop, e*meshRadius n ≤ (railRadius m n:ℝ) := by
  let e := 1/(m:ℝ)^9
  have ep : 0 < e := by unfold e;positivity
  have rad : Slope (fun n => (railRadius m n:ℤ)) e := radius_slope m
  refine ⟨e/2,half_pos ep,?_⟩
  filter_upwards [rad.eventually_const_lt (show e/2 < e by linarith)] with n h
  simpa only [Int.cast_natCast] using ((lt_div_iff₀ (mesh_pos n)).mp h).le

theorem patch_port (clr : Clear R v m) (mp : 0 < m) (i : L.Label m) :
    R.Port (L.patch v m i) := by
  have off (g : Level) (h : g ∈ catalog R.stack) : Offset (L.patch v m i) g := by
    intro f hf eq
    exact (L.patch_off clr i (Finset.mem_image_of_mem grade h) f hf eq).elim
  obtain ⟨l,r,d,u⟩ := side_levels R.w (B:=R.stack) (by simp [stack,kit])
  refine ⟨⟨L.patch_rate i v,?_,?_,?_,?_⟩,off _ R.vertical_mem,off _ R.horizontal_mem⟩
  · exact Eventually.of_forall fun n => ⟨L.point v m n i,by
      rw [patch,Rect.box_sites];simp [boxAround,latticeDist_self]⟩
  · left
    obtain ⟨e,ep,h⟩ := large_radius mp
    refine ⟨e,ep,?_⟩
    filter_upwards [h] with n big
    simp only [patch,Rect.box,Int.cast_add,Int.cast_sub,Int.cast_natCast]
    linarith only [big,Nat.cast_nonneg (α:=ℝ) (railRadius m n)]
  · intro f hf
    have mem : f ∈ margins (L.patch v m i) := by rw [marginal];exact Finset.mem_union_left _ hf
    exact ⟨L.patch_off clr i l f mem,L.patch_off clr i r f mem⟩
  intro f hf
  have mem : f ∈ margins (L.patch v m i) := by rw [marginal];exact Finset.mem_union_right _ hf
  exact ⟨L.patch_off clr i d f mem,L.patch_off clr i u f mem⟩

#print axioms patch_port
end Latch
end Banks.Room
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
