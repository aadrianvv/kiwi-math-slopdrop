import KiwiLean.R404.RingRoughPaintLift

/-! A raster can be selected before any coarse scale. Its
opposite-face gaps diverge and all its cut grades are nonzero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
def ratios : Set ℝ := range (fun q : ℚ => (q:ℝ))
theorem count_ratios : ratios.Countable := countable_range _

def baseLines := squareLines (thickness 1) (1:ℚ) (by
  rw [Rat.cast_one];exact thickness_rate one_pos)

variable {F : Finset Pixel}

theorem avoids.stamped (a : avoids F ratios) : Stamped baseLines (pixels F) := by
  intro d hd
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  have x := a true p hp p hp
  have y := a false p hp p hp
  simp only [one_mul,Bool.false_eq_true,ite_true,ite_false] at x y
  simp only [margins,Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,
    pixelRect,add_sub_cancel_right]
  unfold baseLines
  exact ⟨exact_low _ x.2.1,exact_high _ x.2.2,exact_low _ y.2.1,exact_high _ y.2.2⟩

theorem avoids.nonzero (a : avoids F ratios) : 0 ∉ grades (pixels F) := by
  have hi (x : ℝ) : Slope (fun n => ⌈x*meshRadius n⌉-1) x := by
    simpa [Int.floor_neg,sub_eq_add_neg] using ((Slope.floor (-x)).mul (-1)).add (-1)
  have zero : (0:ℝ) ∈ ratios := ⟨0,Rat.cast_zero⟩
  intro bad
  obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp bad
  obtain ⟨d,hd,mem⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  have x := a true p hp p hp
  have y := a false p hp p hp
  simp only [one_mul,Bool.false_eq_true,ite_true,ite_false] at x y
  simp only [margins,Finset.mem_insert,Finset.mem_singleton,pixelRect,add_sub_cancel_right] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · rw [(Slope.floor _).grade_eq] at eq
    exact x.2.1 (eq.symm ▸ zero)
  · rw [(hi _).grade_eq] at eq
    exact x.2.2 (eq.symm ▸ zero)
  · rw [(Slope.floor _).grade_eq] at eq
    exact y.2.1 (eq.symm ▸ zero)
  rw [(hi _).grade_eq] at eq
  exact y.2.2 (eq.symm ▸ zero)

theorem avoids.wide (a : avoids F ratios) (K M : ℕ) :
    ∀ᶠ n in atTop, WideWith K M n (pixels F) (pixels F) := by
  have pair (p) (hp : p ∈ F) (q) (hq : q ∈ F) :
      ∀ᶠ n in atTop, Bands K M (pixelRect (meshRadius n) p) (pixelRect (meshRadius n) q) := by
    have x := a true p hp q hq
    have y := a false p hp q hq
    simp only [one_mul,Bool.false_eq_true,ite_true,ite_false] at x y
    exact (low_separated x.1 K M).and (low_separated y.1 K M)
  refine (eventually_all_finset _).mpr fun d hd =>
    (eventually_all_finset _).mpr fun t ht => ?_
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
  exact (pair p hp q hq).and (pair q hq p hp)

#print axioms avoids.stamped
#print axioms avoids.nonzero
#print axioms avoids.wide
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
