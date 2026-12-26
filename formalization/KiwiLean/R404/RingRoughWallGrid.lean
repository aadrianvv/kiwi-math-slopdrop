import KiwiLean.R404.RingRoughWallTile

/-! A grid mesh and an irrational raster admit common reference lines.
The grid uses all integer multiples of one rounded mesh width. The
irrational walls can instead be rounded separately without ties. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
theorem Slope.mul {f : Level} {x : ℝ} (a : Slope f x) (k : ℤ) :
    Slope (fun n => k*f n) (k*x) := by
  unfold Slope at *
  simpa only [Int.cast_mul,mul_div_assoc] using a.const_mul (k:ℝ)

def grid (q : ℚ) : Lines where
  cut x := if h : ∃ k : ℤ, k*(q:ℝ) = x then
      fun n => h.choose*⌊(q:ℝ)*meshRadius n⌋
    else fun n => ⌊x*meshRadius n⌋
  tracks x := by
    split
    next h => simpa only [h.choose_spec] using (Slope.floor q).mul h.choose
    exact Slope.floor x

def Steps (L : Lines) (r : ℕ → ℕ) := ∀ k : ℤ, Tracks L (fun n => k*(r n:ℤ))

theorem grid_steps {q : ℚ} (qp : 0 < (q:ℝ)) {r : ℕ → ℕ}
    (eq : ∀ n, r n = ⌊(q:ℝ)*meshRadius n⌋₊) : Steps (grid q) r := by
  intro k
  refine ⟨k*(q:ℝ),0,Eventually.of_forall fun n => ?_⟩
  have hit : ∃ j : ℤ, j*(q:ℝ) = k*(q:ℝ) := ⟨k,rfl⟩
  have id : hit.choose = k := by
    exact_mod_cast mul_right_cancel₀ qp.ne' hit.choose_spec
  simp only [eq,Int.natCast_floor_eq_floor (mul_nonneg qp.le (mesh_pos n).le),grid,
    dite_eq_left hit,id,add_zero]

theorem grid_low (q : ℚ) {x : ℝ} (irr : x ∉ range (fun q : ℚ => (q:ℝ))) :
    Tracks (grid q) (fun n => ⌊x*meshRadius n⌋) := by
  refine ⟨x,0,Eventually.of_forall fun n => ?_⟩
  have off : ¬∃ k : ℤ, k*(q:ℝ) = x := by
    rintro ⟨k,rfl⟩
    exact irr ⟨k*q,by simp⟩
  simp only [grid,dite_eq_right off,add_zero]

theorem grid_high (q : ℚ) {x : ℝ} (irr : x ∉ range (fun q : ℚ => (q:ℝ))) :
    Tracks (grid q) (fun n => ⌈x*meshRadius n⌉-1) := by
  apply (grid_low q irr).congr
  refine Eventually.of_forall fun n => ?_
  have off : x*meshRadius n ∉ range Int.cast := by
    rintro ⟨k,h⟩
    refine irr ⟨(k:ℚ)/((n:ℚ)+1),?_⟩
    push_cast
    exact (div_eq_iff (mesh_pos n).ne').mpr h
  simp only [(Int.ceil_eq_floor_add_one_iff_notMem _).mpr off,add_sub_cancel_right]

theorem grid_pixel (q : ℚ) {F : Finset Pixel} (gen : GenericRaster F) {p : Pixel} (hp : p ∈ F) :
    Aligned (grid q) (fun n => pixelRect (meshRadius n) p) := by
  obtain ⟨_,xl,xh⟩ := gen.2 true p hp p hp
  obtain ⟨_,yl,yh⟩ := gen.2 false p hp p hp
  exact ⟨(grid_low q xl).add 1,grid_high q xh,(grid_low q yl).add 1,grid_high q yh⟩

theorem grid_pixels (q : ℚ) {F : Finset Pixel} (gen : GenericRaster F) :
    AlignedSet (grid q) (pixels F) := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  exact grid_pixel q gen hp

#print axioms grid_steps
#print axioms grid_pixels
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
