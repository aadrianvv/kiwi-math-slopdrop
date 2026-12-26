import KiwiLean.R404.Dec26OrdinaryPolygonClock
import KiwiLean.R404.Dec26HoneycombWallInterpolation

/-! A genuinely jointly parametrized, continuous side comparison. Both
curves run at one actual edge per clock interval. Their Cartesian error
is bounded uniformly in the parameter by three mesh units. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set unitInterval KiwiLean.R404.OrdinaryPolygon
open scoped unitInterval

def physical (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := ((z.1+z.2/2)/R,Real.sqrt 3*z.2/2/R)
def steps (D : Rect) (s : Side) := (length D s).toNat
def zig (D : Rect) (s : Side) (t : I) := polygon (fun i : ℕ => dualAxial (knot D s i)) (steps D s) t
def straight (D : Rect) (s : Side) (t : I) := polygon (fun i : ℕ => clockPoint D s i) (steps D s) t

theorem steps_pos (D : Rect) (s : Side) (w : D.xlo≤D.xhi) (h : D.ylo≤D.yhi) :
    0 < steps D s ∧ (steps D s : ℤ)=length D s := by
  have hp : 0 < length D s := by cases s <;> dsimp [length] <;> omega
  change 0 < (length D s).toNat ∧ ((length D s).toNat : ℤ) = length D s
  omega

theorem physical_continuous (R : ℝ) : Continuous (physical R) := by
  unfold physical; fun_prop

theorem side_comparator (R : ℝ) (rp : 0<R) (D : Rect) (s : Side)
    (w : D.xlo≤D.xhi) (height : D.ylo≤D.yhi) :
    Continuous (physical R ∘ zig D s) ∧ Continuous (physical R ∘ straight D s) ∧
    ∀ t : I, dist (physical R (zig D s t)) (physical R (straight D s t)) ≤ 3/R := by
  refine ⟨(physical_continuous R).comp (polygon_continuous _ _),
    (physical_continuous R).comp (polygon_continuous _ _),?_⟩
  intro t
  let m := steps D s
  obtain ⟨hp,hm⟩ := steps_pos D s w height
  let u := (m:ℝ)*(t:ℝ)
  have ul : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have uh : u ≤ m := (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg m)).trans_eq (mul_one _)
  obtain ⟨k,km,l,r⟩ := cell_exists m hp u ul uh
  have less : (k : ℤ)<length D s := by rw [←hm]; exact_mod_cast km
  have A := interpolated_cartesian D s k w height (by exact_mod_cast Nat.zero_le k) less
    (u-k) (sub_nonneg.mpr l) (by linarith only [r]) R rp
  have z := polygon_at (fun i : ℕ => dualAxial (knot D s i)) m k km t l r
  have v := polygon_at (fun i : ℕ => clockPoint D s i) m k km t l r
  change dist (physical R (polygon _ m t)) (physical R (polygon _ m t)) ≤ 3/R
  rw [z,v]
  simpa only [physical,Prod.dist_eq,Real.dist_eq,max_le_iff,Nat.cast_succ,mix,u] using A

#print axioms side_comparator
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end
