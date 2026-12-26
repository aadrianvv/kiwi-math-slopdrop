import KiwiLean.R404.RingRoughRailStamp

/-! The two opposite edges of a centered lattice square use the cuts
−r−1 and r. These are rational physical levels, disjoint from
all raster levels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {r : ℕ → ℕ} {a : ℚ}

def squareLines (r : ℕ → ℕ) (a : ℚ) (lim : Slope (fun n => (r n : ℤ)) a) : Lines where
  cut x := if x = -(a:ℝ) then fun n => -(r n:ℤ)-1 else
    if x = a then fun n => (r n:ℤ) else fun n => ⌊x*meshRadius n⌋
  tracks x := by
    split
    next eq =>
      rw [eq]
      simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using
        (lim.mul (-1)).add (-1)
    split
    next eq => rw [eq]; exact lim
    exact Slope.floor x

variable (lim : Slope (fun n => (r n : ℤ)) a)

theorem stamped_box (ap : 0 < (a:ℝ)) :
    Stamped (squareLines r a lim) (box (fun _ => 0) r) := by
  have off : (a:ℝ) ≠ -(a:ℝ) := by linarith
  have l : ExactCut (squareLines r a lim) (fun n => -(r n:ℤ)-1) :=
    ⟨-(a:ℝ),by simp [squareLines]⟩
  have h : ExactCut (squareLines r a lim) (fun n => (r n:ℤ)) :=
    ⟨a,by simp [squareLines,off]⟩
  simp only [Stamped,box,single,margins,Finset.forall_mem_insert,Finset.mem_singleton,
    forall_eq,Rect.box,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub]
  exact ⟨l,h,l,h⟩

theorem exact_low {x : ℝ} (irr : x ∉ range (fun q : ℚ => (q:ℝ))) :
    ExactCut (squareLines r a lim) (fun n => ⌊x*meshRadius n⌋) := by
  have off : x ≠ -(a:ℝ) := fun h => irr ⟨-a,by simp only [Rat.cast_neg,h]⟩
  have miss : x ≠ (a:ℝ) := fun h => irr ⟨a,h.symm⟩
  exact ⟨x,by simp [squareLines,off,miss]⟩

theorem exact_high {x : ℝ} (irr : x ∉ range (fun q : ℚ => (q:ℝ))) :
    ExactCut (squareLines r a lim) (fun n => ⌈x*meshRadius n⌉-1) := by
  apply (exact_low lim irr).congr
  refine Eventually.of_forall fun n => ?_
  have off : x*meshRadius n ∉ range Int.cast := by
    rintro ⟨k,h⟩
    refine irr ⟨(k:ℚ)/((n:ℚ)+1),?_⟩
    push_cast
    exact (div_eq_iff (mesh_pos n).ne').mpr h
  simp only [(Int.ceil_eq_floor_add_one_iff_notMem _).mpr off,add_sub_cancel_right]

theorem stamped_pixels {F : Finset Pixel} (gen : GenericRaster F) :
    Stamped (squareLines r a lim) (pixels F) := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨_,xl,xh⟩ := gen.2 true p hp p hp
  obtain ⟨_,yl,yh⟩ := gen.2 false p hp p hp
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,
    pixelRect,add_sub_cancel_right]
  exact ⟨exact_low lim xl,exact_high lim xh,exact_low lim yl,exact_high lim yh⟩

#print axioms stamped_box
#print axioms stamped_pixels
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
