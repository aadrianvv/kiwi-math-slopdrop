import KiwiLean.R404.Dec26WholeExteriorBlocksWire
/-! An additive two-tip separator using only the already public
single-tip star-neighbour winding theorem. No private declaration,
edit to the old separator, or dependent-cache invalidation is needed.
Among two disconnected components, at least one contains a rightmost
point of their union. It can reach an eastward zero-winding witness by
one step missing even the nearest exterior neighbours of the other
component. This also handles two components tied in the x-coordinate. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

private theorem behind_east {u w:Site}(h:u.1≤w.1)(e:adjacent u (w.1+1,w.2)):
    u=w ∨ adjacent u w:=by
  obtain ⟨i,j⟩:=u
  obtain ⟨a,b⟩:=w
  rw [Frame.enum_adjacent] at e ⊢
  simp only [Prod.mk.injEq] at *
  omega

private theorem side_separates (U B:Set Site)(fin:U.Finite)
    (touch:∀a∈U,∀b,adjacent a b→b∈B){x y w:Site}
    (hx:x∈U)(yw:Walk U y w)(no:¬Walk U x y)(bound:∀v,Walk U x v→v.1≤w.1):
    WindingEvent (B\U) x y:=by
  let X:Set Site:={z|Walk U x z}
  let Y:Set Site:={z|Walk U y z}
  have fx:X.Finite:=fin.subset fun _ h=>h.target_mem
  let F:=fx.toFinset
  have mem {v:Site}:v∈F↔Walk U x v:=fx.mem_toFinset
  let E:=exteriorNeighbors (F:Set Site)
  have noY {v:Site}(vy:v∈Y):v∉E:=by
    rintro ⟨_,u,us,edge⟩
    exact no (((mem.mp us).tail edge vy.target_mem).trans vy.symm)
  let t:Site:=(w.1+1,w.2)
  have notT:t∉E:=by
    rintro ⟨_,u,us,edge⟩
    have ux:=mem.mp us
    rcases behind_east (bound u ux) edge with same|ad
    · exact no ((same ▸ ux).trans yw.symm)
    exact no ((ux.tail ad yw.target_mem).trans yw.symm)
  have step:adjacent w t:=(Frame.enum_adjacent _ _ _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  have wpath:Walk Y y w:=by
    exact (yw.restrict_of_component (V:=Y) (fun _ v=>v)).mono inter_subset_right
  have path:Walk (Y∪{t}) y t:=(wpath.mono subset_union_left).tail step (Or.inr rfl)
  have dis:Disjoint (Y∪{t}) E:=by
    apply disjoint_left.mpr
    rintro z (h|h) ez
    · exact noY h ez
    exact notT ((mem_singleton_iff.mp h) ▸ ez)
  obtain ⟨a,p,near,nonzero⟩:=exists_exteriorNeighbors_nonzero_scan F (mem.mpr (Walk.refl hx))
  have er:scan p t.1 t.2=0:=by
    rw [scan_of_left p,sub_self]
    intro z hz
    obtain ⟨_,b,mb,adj⟩:=near z hz
    have m:=bound b (mem.mp mb)
    have d:=adjacent_first_le adj
    change z.1≤w.1+1
    omega
  have xy:=winding_vanishes_off_connector path dis p near
  refine ⟨a,p,?_,?_⟩
  · intro z hz
    obtain ⟨nf,b,mb,e⟩:=near z hz
    have xb:=mem.mp mb
    exact ⟨touch b xb.target_mem z e,fun zu=>nf (mem.mpr (xb.tail e zu))⟩
  unfold differenceScan at xy ⊢
  omega

theorem finite_signed_from_one_tip (U B:Set Site)(fin:U.Finite)
    (touch:∀a∈U,∀b,adjacent a b→b∈B){x y:Site}(hx:x∈U)(hy:y∈U):
    (¬Walk U x y)↔ WindingEvent (B\U) x y:=by
  constructor
  · intro no
    let T:Set Site:={v|Walk U x v ∨ Walk U y v}
    have ft:T.Finite:=fin.subset fun _ h=>h.elim Walk.target_mem Walk.target_mem
    have xT:x∈ft.toFinset:=ft.mem_toFinset.mpr (Or.inl (Walk.refl hx))
    obtain ⟨w,wm,hi⟩:=ft.toFinset.exists_max_image (fun z:Site=>z.1) ⟨x,xT⟩
    rcases ft.mem_toFinset.mp wm with xw|yw
    · have swapped:=side_separates U B fin touch hy xw (fun q=>no q.symm)
        (fun v q=>hi _ (ft.mem_toFinset.mpr (Or.inr q)))
      obtain ⟨a,p,ins,k⟩:=swapped
      exact ⟨a,p,ins,by unfold differenceScan at k ⊢;omega⟩
    exact side_separates U B fin touch hx yw no (fun v q=>hi _ (ft.mem_toFinset.mpr (Or.inl q)))
  rintro ⟨a,p,ins,k⟩ path
  exact k (winding_vanishes_off_connector path (disjoint_left.mpr (fun _ z h=>h.2 z)) p ins)

#print axioms finite_signed_from_one_tip
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

