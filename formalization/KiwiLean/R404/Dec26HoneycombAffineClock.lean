import KiwiLean.R404.Dec26HoneycombFourWalls

/-! The integer reference really is the standard monotone four-side
parametrization, independent of how many microscopic edges occur on a
side. Rounding can therefore be compared to one fixed physical Jordan
loop, rather than a different formal limit for each mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set unitInterval KiwiLean.R404.OrdinaryPolygon
open scoped unitInterval

theorem affine_polygon (A B : ℝ×ℝ) (m : ℕ) (hp : 0 < m) (t : I) :
    polygon (fun k : ℕ => mix ((k:ℝ)/m) A B) m t = mix t A B := by
  let u := (m:ℝ)*(t:ℝ)
  have ul : 0≤u := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have uh : u≤m := (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg m)).trans_eq (mul_one _)
  obtain ⟨k,km,l,r⟩ := cell_exists m hp u ul uh
  rw [polygon_at _ m k km t l r]
  have ne : (m:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  ext <;> simp only [mix,Nat.cast_succ] <;> field_simp [ne] <;> ring

theorem clock_as_mix (D : Rect) (s : Side) (n : ℤ) :
    clockPoint D s n = mix ((n:ℝ)/(length D s:ℝ)) (corner D s) (corner D s.next) := by
  cases s <;> ext <;> simp [clockPoint,corner,sideSpan,Side.next,mix] <;> ring

theorem straight_as_side (D : Rect) (s : Side) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) (t : I) :
    straight D s t = mix t (corner D s) (corner D s.next) := by
  obtain ⟨p,m⟩ := steps_pos D s w h
  have same (k : ℕ) : clockPoint D s k = mix ((k:ℝ)/(steps D s:ℝ)) (corner D s) (corner D s.next) := by
    rw [clock_as_mix D s k,←m,Int.cast_natCast,Int.cast_natCast]
  simp only [straight,same,affine_polygon _ _ _ p]

#print axioms affine_polygon
#print axioms straight_as_side
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end
