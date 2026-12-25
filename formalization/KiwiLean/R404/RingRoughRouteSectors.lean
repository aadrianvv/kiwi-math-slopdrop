import KiwiLean.R404.RingRoughRouteOrder

/-! Digitize an intermediate square rim with half-open intervals in
the actual cyclic key. Simultaneous two-colour transits are excluded
at all gates, so consecutive marked contacts get strictly increasing
sector numbers, without any separation hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Clock Corridor Seam.Arms Nolin Nolin.Gates PivotalAngle
open scoped Classical

structure RoadScale (l r h s : ℕ) (R : ℝ) : Prop where
  pos : 1 ≤ r
  fine : 2*r+2 ≤ h
  gap : 2*h+3 ≤ l*r
  low : s+h+3 ≤ l*r
  high : 2*((2*(l*r)+h+3:ℕ):ℝ) < R-1

variable {l r h s : ℕ} {R : ℝ} {u : Config}

theorem RoadScale.far (scale : RoadScale l r h s R) {x : Site} (out : R-1 ≤ euclideanRadius x) :
    2*(l*r)+h+3 < latticeDist 0 x := by
  exact_mod_cast (show (↑(2*(l*r)+h+3:ℕ):ℝ) < (latticeDist 0 x:ℝ) by
    linarith only [scale.high,out,euclideanRadius_le_two_latticeDist_zero x])

theorem RoadScale.room (scale : RoadScale l r h s R) :
    boxAround 0 (2*(l*r)+h+3) ⊆ inside R := by
  exact fun z hz => lt_of_not_ge fun bad =>
    (scale.far (le_trans (sub_le_self R zero_le_one) bad)).not_ge hz

def sector (r : ℕ) (i : Fin (8*l)) :=
  {x | latticeDist 0 x = l*r ∧ (i.val:ℤ)*r ≤ rimKey (l*r) x ∧ rimKey (l*r) x < (i.val:ℤ)*r+r}

theorem sector_mem {x : Site} (rp : 1 ≤ r) (size : 2 ≤ l*r) (atR : latticeDist 0 x = l*r) :
    ∃ i : Fin (8*l), x ∈ sector r i := by
  obtain ⟨lo,hi⟩ := rim_bounds size atR
  let k := (rimKey (l*r) x).toNat
  have eq : (k:ℤ) = rimKey (l*r) x := Int.toNat_of_nonneg lo
  have bd : k < 8*l*r := by
    rw [mul_assoc]
    exact_mod_cast (show (k:ℤ) < 8*↑(l*r) by omega)
  let a := k/r
  have small : a < 8*l := (Nat.div_lt_iff_lt_mul rp).mpr bd
  have low : (a:ℤ)*r ≤ k := by exact_mod_cast Nat.div_mul_le_self k r
  have high : (k:ℤ) < (a:ℤ)*r+r := by
    have key := Nat.mod_add_div k r
    rw [mul_comm] at key
    exact_mod_cast (show k < a*r+r by unfold a;have := Nat.mod_lt k rp;omega)
  exact ⟨⟨a,small⟩,atR,low.trans_eq eq,eq.symm.trans_lt high⟩

theorem sector_order {x y : Site} {i j : Fin (8*l)} (hx : x ∈ sector r i)
    (hy : y ∈ sector r j) (ij : i < j) : rimKey (l*r) x < rimKey (l*r) y := by
  refine hx.2.2.trans_le (le_trans ?_ hy.2.1)
  exact_mod_cast (show i.val*r+r ≤ j.val*r by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ij)

theorem sector_near {x : Site} {i : Fin (8*l)} (size : 2 ≤ l*r) (hx : x ∈ sector r i) :
    x ∈ gate r (rowPoint l r i) := by
  have mem : rowPoint l r i ∈ row l r := row_mem.mpr ⟨i,rfl⟩
  have hi : (i.val:ℤ)*r < 8*↑(l*r) := by
    have rp : 0 < r := Nat.pos_of_ne_zero (fun e => by simp [e] at size)
    exact_mod_cast (show i.val*r < 8*(l*r) by
      rw [← mul_assoc];exact Nat.mul_lt_mul_of_pos_right i.isLt rp)
  have key : rimKey (l*r) (rowPoint l r i) = (i.val:ℤ)*r := by
    unfold rowPoint
    rw [← Nat.cast_mul]
    exact key_rimAt (by positivity) (by omega)
  change latticeDist (rowPoint l r i) x ≤ 2*r
  by_contra! far
  have := hx.2
  have := (rimKey_gap (row_dist mem) hx.1 far (by omega)).1
  omega

#print axioms sector_mem
#print axioms sector_near
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
