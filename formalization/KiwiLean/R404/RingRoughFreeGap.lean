import KiwiLean.R404.RingRoughFreePort

/-! On the common refined mesh both terminal displacements
are controlled by their labels. A uniformly positive fraction of the
old gap survives. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

variable {K j k n r : ℕ} {D P Q : Rect}

theorem changed (K j n : ℕ) (d x : ℤ) :
    x*(K*n:ℕ)-(j*n:ℕ) ≤ change K j d x*n ∧
      change K j d x*n ≤ x*(K*n:ℕ)+(j*n:ℕ) := by
  obtain ⟨a,b⟩ := change_le K j d x
  simpa only [Nat.cast_mul,sub_mul,add_mul,mul_assoc] using
    And.intro (mul_le_mul_of_nonneg_right a (Int.natCast_nonneg n))
      (mul_le_mul_of_nonneg_right b (Int.natCast_nonneg n))

theorem moved (D P : Rect) (le : j*n ≤ r) :
    (stretch (move D P K j) n).sites ⊆ ((stretch P (K*n)).grow r).sites ∧
      (stretch P (K*n)).sites ⊆ ((stretch (move D P K j) n).grow r).sites := by
  have a := changed K j n D.xhi P.xlo
  have b := changed K j n D.xhi P.xhi
  have c := changed K j n D.yhi P.ylo
  have d := changed K j n D.yhi P.yhi
  constructor <;> intro z hz <;>
    simp only [stretch,move,Rect.sites,Set.mem_ofPred_eq,Rect.grow] at hz ⊢ <;> omega

theorem Active.at_scale (a : Active P) (n : ℕ) : Active (stretch P n) :=
  ⟨mul_le_mul_of_nonneg_right a.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right a.2 (Int.natCast_nonneg n)⟩

theorem moved_gap (h : Geometry D P Q) (sm : 2*(j+k) < K) (np : 0 < n)
    {x y : Site} (hx : x ∈ (stretch (move D P K j) n).sites)
    (hy : y ∈ (stretch (move D Q K k) n).sites) : K*n ≤ 2*latticeDist x y := by
  obtain ⟨a,b⟩ := h.src.active.at_scale (K*n)
  obtain ⟨c,d⟩ := h.dst.active.at_scale (K*n)
  obtain ⟨z,m,dx⟩ := Rect.grow_near a b _ ((moved D P le_rfl).1 hx)
  obtain ⟨w,o,dy⟩ := Rect.grow_near c d _ ((moved D Q le_rfl).1 hy)
  have old := stretch_gap h.off (Nat.mul_pos (by omega : 0<K) np) m o
  have small := Nat.mul_le_mul_right n sm.le
  rw [mul_assoc,add_mul] at small
  rw [latticeDist_comm] at dx
  have l := latticeDist_triangle z x w
  have r := latticeDist_triangle x y w
  omega

theorem Geometry.moved (h : Geometry D P Q) (sm : 2*(j+k) < K) (jp : 0 < j) (kp : 0 < k) :
    Geometry (stretch D K) (move D P K j) (move D Q K k) := by
  refine ⟨h.size.stretch (by omega),(move_inside h.src h.first h.size (by omega) jp).inside,
    (move_inside h.dst h.last h.size (by omega) kp).inside,move_segment h.src _ (by omega),
    move_segment h.dst _ (by omega),disjoint_left.mpr ?_⟩
  intro x a b
  have eq (R : Rect) : stretch R 1 = R := by simp [stretch]
  have low := moved_gap h sm (n:=1) one_pos (x:=x) (y:=x) (by rwa [eq]) (by rwa [eq])
  rw [latticeDist_self] at low
  omega

#print axioms Geometry.moved

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
