import KiwiLean.R404.RingRoughRationalDilate
import KiwiLean.R404.Dec25CorridorPhysicalRectangles

/-! The uniform boundary estimate for every moving literal box needs
only endpoint convergence and a positive physical gap. Both colors
are covered on the same realization. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {d p q : Tile} {w : Seam.Window}

theorem Limit.grow (a : Limit p w) (m : ℕ) :
    Limit (fun n => (p n).grow (cellsAt (meshRadius n) (1/(m:ℝ)))) (padWindow w (1/(m:ℝ))) := by
  have sm : Slope (fun n => (cellsAt (meshRadius n) (1/(m:ℝ)) : ℤ)) (1/(m:ℝ)) := by
    simp only [Slope,Int.cast_natCast]
    exact cellsAt_scaled meshRadius mesh_pos mesh_big (by positivity)
  exact ⟨a.xl.minus sm,a.xh.plus sm,a.yl.minus sm,a.yh.plus sm⟩

theorem Limit.bounded (a : Limit p w) {M : ℝ} (x : w.r-w.l < M) (y : w.t-w.b < M) :
    ∀ᶠ n in atTop, (p n).smallAt (meshRadius n) M := by
  filter_upwards [(a.xh.minus a.xl).eventually_lt_const x,
    (a.yh.minus a.yl).eventually_lt_const y] with n b c
  simpa only [Rect.smallAt,Int.cast_sub] using And.intro b c

theorem inside_site {P D : Rect} (live : P.sites.Nonempty) (sub : P.sites ⊆ D.sites) :
    P.inside D ∧ P.xlo ≤ P.xhi ∧ P.ylo ≤ P.yhi := by
  obtain ⟨z,hz⟩ := live
  have x := hz.1.trans hz.2.1
  have y := hz.2.2.1.trans hz.2.2.2
  have lo := sub (show (P.xlo,P.ylo) ∈ P.sites from ⟨le_rfl,x,le_rfl,y⟩)
  have hi := sub (show (P.xhi,P.yhi) ∈ P.sites from ⟨x,le_rfl,y,le_rfl⟩)
  exact ⟨⟨lo.1,hi.2.1,lo.2.2.1,hi.2.2.2⟩,x,y⟩

def trouble (d p q : Tile) (m n : ℕ) : Set Config :=
  let r := cellsAt (meshRadius n) (1/(m:ℝ))
  {u | ∃ b : Bool, ¬ (across ((d n).sites ∩ {z | u z = b})
      ((p n).grow r).sites ((q n).grow r).sites ↔
    across ((d n).sites ∩ {z | u z = b}) (p n).sites (q n).sites)}

theorem small_trouble {P Q : Seam.Window} (a : Limit p P) (b : Limit q Q)
    (lp : Live p) (lq : Live q) (sub : ∀ n, (p n).sites ⊆ (d n).sites ∧ (q n).sites ⊆ (d n).sites)
    (far : Remote p q) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ n in atTop, (siteLaw critical).real (trouble d p q m n) < ε := by
  obtain ⟨r,rp,gap⟩ := far
  obtain ⟨A,big⟩ := exists_nat_gt
    (max (max (P.r-P.l) (P.t-P.b)) (max (Q.r-Q.l) (Q.t-Q.b))+1)
  rw [← lt_sub_iff_add_lt,max_lt_iff,max_lt_iff,max_lt_iff] at big
  filter_upwards [physical_rectangle_ports meshRadius mesh_pos mesh_big A
    (show 0 < r/3 by positivity) ep] with m budget
  filter_upwards [budget,gap,lp,lq,a.bounded big.1.1 big.1.2,b.bounded big.2.1 big.2.2]
    with n pay ok hit yes small tiny
  obtain ⟨ps,px,py⟩ := inside_site hit (sub n).1
  obtain ⟨qs,qx,qy⟩ := inside_site yes (sub n).2
  apply pay (d n) (p n) (q n) ps qs px py qx qy small tiny
  intro x hx y hy
  exact lt_of_lt_of_le (by linarith : 2*(r/3) < r)
    ((le_div_iff₀ (mesh_pos n)).mpr (ok x hx y hy))

#print axioms small_trouble
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
