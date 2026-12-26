import KiwiLean.R404.RingRoughExactLine

/-! A union over at most sixteen pairs of sides suffices for
every two-terminal rectangle. All unions are on the original
configuration and no independence of different sides is needed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
variable {D P Q : Rect} {b : Bool}

def between (D P Q : Rect) (b : Bool) (i : Face × Face) :=
  openPath (stretch D) (stretch (edge P i.1)) (stretch (edge Q i.2)) b

theorem endpoints (p : Active P) (q : Active Q) (off : Disjoint P.sites Q.sites) (D : Rect) (b : Bool) :
    anyPath (Finset.univ.image (between D P Q b)) =ᶠ[atTop]
      openPath (stretch D) (stretch P) (stretch Q) b := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have far := stretch_apart off np
  ext ω
  constructor
  · rintro ⟨E,hE,w⟩
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨x,hx,y,hy,path⟩ := w
    exact ⟨x,inside_stretch (edge_inside p i) n hx,y,inside_stretch (edge_inside q j) n hy,path⟩
  rintro ⟨x,hx,y,hy,path⟩
  obtain ⟨i,z,hz,t⟩ := until_edge path hx (disjoint_left.mp far.symm hy)
  have old := inside_stretch (edge_inside p i) n hz
  obtain ⟨j,w,hw,s⟩ := until_edge t.symm hy (disjoint_left.mp far old)
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ (i,j)),z,hz,w,hw,s.symm⟩

theorem edge_sub (h : Active P) (p : P.inside D) (i : Face) : (edge P i).inside D := by
  obtain ⟨l,r,a,b⟩ := edge_inside h i
  exact ⟨p.1.trans l,r.trans p.2.1,p.2.2.1.trans a,b.trans p.2.2.2⟩

theorem pair_adjoin (b : Bool) (proper : Proper D) (p : P.inside D) (q : Q.inside D)
    (off : Disjoint P.sites Q.sites) : Adjoin segments (event D P Q b) := by
  have ok : Adjoin segments (openPath (stretch D) (stretch P) (stretch Q) b) := by
    by_cases active : Active P ∧ Active Q
    · obtain ⟨a,c⟩ := active
      refine (split_paths _ ?_).congr (endpoints a c off D b) (path_ms _ _ _ _)
      intro E hE
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hE
      exact line_adjoin b proper (edge_sub a p i) (edge_sub c q j) (edge_flat _ _) (edge_flat _ _)
        (off.mono (Rect.inside_sub (edge_inside a i)) (Rect.inside_sub (edge_inside c j)))
    refine full.neg.congr ?_ (path_ms _ _ _ _)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    ext ω
    constructor
    · exact fun h => (h (mem_univ _)).elim
    rintro ⟨_,hx,_,hy,_⟩
    exact (active ⟨active_of_site np hx,active_of_site np hy⟩).elim
  unfold event signed
  split
  · exact ok
  exact ok.neg

theorem patterns_of_segments (pay : PositivePrices segments) : PositivePrices patterns := by
  apply transfer pay
  rintro E ⟨D,P,Q,b,proper,off,rfl⟩
  rw [clips]
  exact pair_adjoin b proper (cut_inside D P) (cut_inside D Q) (cuts_off D off)

#print axioms patterns_of_segments
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
