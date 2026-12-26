import KiwiLean.R404.DrivePanelShape

/-! An enlargement in physical distance costs at most twice
that enlargement in the lattice coordinates. Whole cells inside the
port budget therefore cover all sufficiently small physical perturbations. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric QuadLimit
namespace Rhombus
open Square GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n r : ℕ} {P : Rect} {x : Site}

theorem close_to_window (kp : 0 < k) {w : ℂ} (m : w ∈ expand (k*n) '' window k P)
    (near : 2*dist (center x) w ≤ r) : x ∈ ((stretch P n).grow r).sites := by
  obtain ⟨_,⟨u,⟨⟨l,h⟩,⟨b,t⟩⟩,rfl⟩,rfl⟩ := m
  have one (s : Bool) := abs_le.mp ((coord_dist s _ _).trans near)
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have eq (a : ℝ) : (k:ℝ)*n*(a/k) = a*n := by field_simp
  have first := one true
  have last := one false
  rw [center_coord,expand,coord_scale,Nat.cast_mul,(embed_coord _ _).1,eq] at first
  rw [center_coord,expand,coord_scale,Nat.cast_mul,(embed_coord _ _).2,eq] at last
  change _ ≤ (x.1:ℝ) - u.1*n ∧ (x.1:ℝ) - u.1*n ≤ _ at first
  change _ ≤ (x.2:ℝ) - u.2*n ∧ (x.2:ℝ) - u.2*n ≤ _ at last
  have cmp (i j : ℤ) := (show (i:ℝ) ≤ j ↔ i ≤ j from Int.cast_le)
  change P.xlo*n-r ≤ x.1 ∧ x.1 ≤ P.xhi*n+r ∧ P.ylo*n-r ≤ x.2 ∧ x.2 ≤ P.yhi*n+r
  simp only [← cmp,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_add]
  have np := Nat.cast_nonneg (α:=ℝ) n
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right l np,first.1],
    by linarith only [mul_le_mul_of_nonneg_right h np,first.2],
    by linarith only [mul_le_mul_of_nonneg_right b np,last.1],
    by linarith only [mul_le_mul_of_nonneg_right t np,last.2]⟩

theorem window_center (kp : 0 < k) (m : center x ∈ expand (k*n) '' window k P) :
    x ∈ (stretch P n).sites := by
  simpa only [Rect.grow, Nat.cast_zero,sub_zero,add_zero] using
    close_to_window (x:=x) (r:=0) kp m (by simp)

theorem InteriorPort.stays (a : InteriorPort k P) (size : r ≤ n)
    (m : x ∈ ((stretch P n).grow r).sites) : x ∈ sites (k*n) := by
  have cmp (u v : ℤ) (h : u < v) : u*n+(r:ℤ) ≤ v*n := by
    have le := mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) (Int.natCast_nonneg n)
    rw [add_mul,one_mul] at le
    omega
  have xl := cmp _ _ a.xl
  have xh := cmp _ _ a.xh
  have yl := cmp _ _ a.yl
  have yh := cmp _ _ a.yh
  simp only [Rect.sites,Set.mem_ofPred_eq,Rect.grow,stretch] at m
  rw [member,Nat.cast_mul,abs_le,abs_le]
  rw [neg_mul] at xl yl
  omega

#print axioms InteriorPort.stays

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
