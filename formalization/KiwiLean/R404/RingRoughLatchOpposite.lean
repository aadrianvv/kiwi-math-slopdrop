import KiwiLean.R404.RingRoughLatchOld

/-! Active gates on opposite rails are separated by a macroscopic
gap. This uses the displaced corner deletion in the active set. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Room.Latch
variable {R : Room} (L : R.Latch) {v : Quadrant} {m : ℕ} {B : ℝ} {i j : L.Label m}

theorem on_rail (v : Quadrant) (n : ℕ) (i : L.Label m) :
    elbowRail (adjusted R v m n) v i.1 (L.point v m n i) := by
  rcases i with ⟨e,k⟩
  cases e <;> rfl

theorem away (n : ℕ) (hit : L.enabled v m n i) :
    L.point v m n i ∉ boxAround (adjusted R v m n) (buffer m n) := by
  intro near
  have cut := hit.2 _ (Finset.mem_insert_self (axisCoord (!i.1) (adjusted R v m n)) _)
  change axisCoord (!i.1) (adjusted R v m n) < axisCoord (!i.1) (L.point v m n i) - buffer m n ∨
    axisCoord (!i.1) (L.point v m n i) + buffer m n < axisCoord (!i.1) (adjusted R v m n) at cut
  rw [boxAround_eq_prod] at near
  obtain ⟨⟨xl,xh⟩,yl,yh⟩ := near
  cases h : i.1 <;> simp only [h,Bool.not_false,Bool.not_true,axisCoord,
    Bool.false_eq_true,ite_true,ite_false] at cut <;> omega

theorem two_widths (mp : 3 ≤ m) : ∀ᶠ n in atTop, 2 * railRadius m n ≤ railWidth m n := by
  have big : 3 ≤ (m:ℝ) := by exact_mod_cast mp
  have gap : 2 < (m:ℝ)^8 := by
    exact lt_of_lt_of_le (by norm_num : (2:ℝ) < 3^8)
      (pow_le_pow_left₀ (by norm_num) big 8)
  have cut : (2:ℝ)*(1/(m:ℝ)^9) < 1/(m:ℝ) := by
    have pos : 0 < (m:ℝ) := by linarith
    field_simp
    linarith
  have thick := ((radius_slope m).mul 2).order (width_slope m)
    (by simpa only [Int.cast_ofNat] using cut)
  filter_upwards [thick] with n ok
  exact_mod_cast ok

theorem opposite (mp : 3 ≤ m) (act : L.Active v m i) (opp : j.1 = !i.1) :
    Remote (L.patch v m i) (L.patch v m j) := by
  obtain ⟨e,ep,h⟩ := large_radius (m:=m) (by omega)
  refine ⟨e,ep,?_⟩
  filter_upwards [act,two_widths mp,h] with n ai wide big x hx y hy
  rw [patch,Rect.box_sites] at hx hy
  have other : elbowRail (adjusted R v m n) v (!i.1) (L.point v m n j) :=
    opp ▸ L.on_rail v n j
  have apart := elbow_opposite_apart (r:=railRadius m n) (h:=railWidth m n)
    (L.on_rail v n i) other (L.away n ai)
  have low : railWidth m n < latticeDist (L.point v m n i) y :=
    lt_of_not_ge fun near => Set.disjoint_left.mp apart hy near
  have tri := latticeDist_triangle (L.point v m n i) x y
  have near : latticeDist (L.point v m n i) x ≤ railRadius m n := hx
  exact big.trans (by exact_mod_cast (show railRadius m n ≤ latticeDist x y by omega))

#print axioms opposite
end Banks.Room.Latch
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
