import KiwiLean.R404.Dec25CorridorSlitRectangles
import KiwiLean.R404.RingWiredNetwork

/-! When a small winding room meets the original boundary, all collar
sites outside the original board form ONE wired piece, including at a
corner. Do not assign those sites a new random color. This also handles
an empty collar exactly and requires neither a generic corner choice nor
a continuum comparison. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

private def outsideAxis (u v a b:ℤ):Set ℤ:={x|u≤x ∧ x≤v ∧ ¬(a≤x ∧ x≤b)}
private theorem outside_interval (u v a b:ℤ)(small:v-u≤b-a):
    ∃l h,outsideAxis u v a b=Icc l h:=by
  by_cases left:u<a
  · refine ⟨u,min v (a-1),?_⟩
    ext x
    simp only [outsideAxis,mem_ofPred_eq,mem_Icc,le_min_iff]
    omega
  refine ⟨max u (b+1),v,?_⟩
  ext x
  simp only [outsideAxis,mem_ofPred_eq,mem_Icc,max_le_iff]
  omega

private theorem product_walk {u v l h:ℤ}{a b:Site}
    (ha:a∈Icc u v×ˢIcc l h)(hb:b∈Icc u v×ˢIcc l h):
    Walk (Icc u v×ˢIcc l h) a b:=
  (walk_integer_row ha.2 ha.1 hb.1).trans (walk_integer_column hb.1 ha.2 hb.2)

/-- A cut may touch two adjacent outside sides, not two opposite sides.
The cross-coordinate corner glues the two exterior rectangular tabs even
in the case of one-cell-thick boundary strips. -/
theorem exterior_connected (V D:Rect)(small:V.smallFor D):
    ∀a∈V.sites \ D.sites,∀b∈V.sites \ D.sites,Walk (V.sites \ D.sites) a b:=by
  obtain ⟨lx,hx,X⟩:=outside_interval V.xlo V.xhi D.xlo D.xhi small.1
  obtain ⟨ly,hy,Y⟩:=outside_interval V.ylo V.yhi D.ylo D.yhi small.2
  let L:=Icc lx hx ×ˢ Icc V.ylo V.yhi
  let H:=Icc V.xlo V.xhi ×ˢ Icc ly hy
  have split:V.sites \ D.sites=L∪H:=by
    ext ⟨x,y⟩
    simp only [L,H,mem_sdiff,mem_union,mem_prod,←X,←Y,outsideAxis,Rect.sites,mem_ofPred_eq,mem_Icc]
    tauto
  rw [split]
  have subX:Icc lx hx⊆Icc V.xlo V.xhi:=by
    rw [←X];exact fun _ v=>⟨v.1,v.2.1⟩
  have subY:Icc ly hy⊆Icc V.ylo V.yhi:=by
    rw [←Y];exact fun _ v=>⟨v.1,v.2.1⟩
  have mix {a b:Site}(p:a∈L)(q:b∈H):Walk (L∪H) a b:=by
    have m:(a.1,b.2)∈L:=⟨p.1,subY q.2⟩
    have n:(a.1,b.2)∈H:=⟨subX p.1,q.2⟩
    exact ((product_walk p m).mono (show L⊆L∪H from subset_union_left)).trans
      ((product_walk n q).mono (show H⊆L∪H from subset_union_right))
  rintro a (p|p) b (q|q)
  · exact (product_walk p q).mono subset_union_left
  · exact mix p q
  · exact (mix q p).symm
  exact (product_walk p q).mono subset_union_right

#print axioms exterior_connected
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
