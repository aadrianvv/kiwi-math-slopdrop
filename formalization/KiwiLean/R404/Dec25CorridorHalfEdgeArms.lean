import KiwiLean.R404.Dec23TwoColorDrawings

/-! A true hex-face contact can be appended to a site walk without
forcing ANY color on the exterior neighbor. Distinct arms may choose
one and the same outside neighbor. Their closed *half*-edges are
nevertheless pairwise disjoint; replacing them by the whole lattice
edges would give an incorrect statement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set
open scoped Classical

def halfEdge (a b:Site):Set Triangular.Plane:=
  {w|∃t:ℝ,0≤t ∧ t≤1/2 ∧ w=edgePoint a b t}

private theorem half_subset (a b:Site):halfEdge a b⊆edgeImage a b:=by
  rintro _ ⟨t,lo,hi,rfl⟩
  exact ⟨t,⟨lo,by linarith⟩,rfl⟩

private theorem target_not_half {a b:Site}(h:adjacent a b):sitePoint b∉halfEdge a b:=by
  rintro ⟨t,_,hi,eq⟩
  have v:1=t:=(edgePoint_injective (adjacent_ne h)) ((edgePoint_one a b).trans eq)
  linarith

theorem facing_halves_disjoint {a b c d:Site}(ab:adjacent a b)(cd:adjacent c d)
    (ac:a≠c)(ad:a≠d)(bc:b≠c):Disjoint (halfEdge a b) (halfEdge c d):=by
  apply disjoint_left.mpr
  intro z za zc
  have za':=half_subset a b za
  have zc':=half_subset c d zc
  obtain ⟨k,hk,hk'⟩:=adjacent_edge_images_nonempty_implies_common_site ab cd ⟨z,za',zc'⟩
  simp only [mem_insert_iff,mem_singleton_iff] at hk hk'
  have bd:b=d:=by
    rcases hk with h|h
    · exact False.elim (hk'.elim (fun k'=>ac (h.symm.trans k')) (fun k'=>ad (h.symm.trans k')))
    · exact hk'.elim (fun k'=>False.elim (bc (h.symm.trans k'))) (fun k'=>h.symm.trans k')
  subst d
  have one: z=sitePoint b:=edgeImage_common_source_inter_subset (adjacent_symm ab) (adjacent_symm cd) ac
    ⟨(edgeImage_symm a b) ▸ za',(edgeImage_symm c b) ▸ zc'⟩
  exact target_not_half ab (one ▸ za)

def halfRoom (V F:Set Site):Set Triangular.Plane:=
  sitePoint '' V ∪ {w|∃a∈V,∃b∈V∪F,adjacent a b ∧ w∈halfEdge a b}

theorem face_rooms_disjoint {V W F:Set Site}(nw:Disjoint V W)(vF:Disjoint V F)(wF:Disjoint W F):
    Disjoint (halfRoom V F) (halfRoom W F):=by
  have d {v w:Site}(vv:v∈V)(ww:w∈W):v≠w:=fun e=>disjoint_left.mp nw vv (e.symm ▸ ww)
  have vf {v w:Site}(vv:v∈V)(ww:w∈W∪F):v≠w:=by
    rcases ww with h|h
    · exact d vv h
    exact fun e=>disjoint_left.mp vF vv (e.symm ▸ h)
  have wf {v w:Site}(vv:v∈V∪F)(ww:w∈W):v≠w:=by
    rcases vv with h|h
    · exact d h ww
    exact fun e=>disjoint_left.mp wF ww (e ▸ h)
  apply disjoint_left.mpr
  intro p v w
  rcases v with ⟨a,va,rfl⟩|⟨a,va,b,vb,ab,pab⟩
  · rcases w with ⟨b,wb,eq⟩|⟨b,wb,c,wc,bc,pbc⟩
    · exact d va wb (sitePoint_injective eq).symm
    have goal: a∈({b,c}:Set Site):=(sitePoint_mem_edgeImage_iff bc).mp (half_subset _ _ pbc)
    simp only [mem_insert_iff,mem_singleton_iff] at goal
    exact goal.elim (d va wb) (vf va wc)
  rcases w with ⟨c,wc,eq⟩|⟨c,wc,d',wd,cd,pcd⟩
  · have goal: c∈({a,b}:Set Site):=(sitePoint_mem_edgeImage_iff ab).mp (eq.symm ▸ (half_subset _ _ pab))
    simp only [mem_insert_iff,mem_singleton_iff] at goal
    exact goal.elim (fun h=>d va wc h.symm) (fun h=>wf vb wc h.symm)
  exact disjoint_left.mp (facing_halves_disjoint ab cd (d va wc) (vf va wd) (wf vb wc)) pab pcd

private theorem reverse_parameter (a b:Site)(t:ℝ):edgePoint a b t=edgePoint b a (1-t):=by
  apply Prod.ext <;> simp only [edgePoint] <;> ring

theorem ordinary_drawing_subset (V F:Set Site):rectangularWalkDrawing V⊆halfRoom V F:=by
  rintro w (p|h)
  · exact .inl p
  obtain ⟨e,⟨t,ht,eq⟩⟩:=mem_iUnion.mp h
  by_cases first:t≤1/2
  · exact .inr ⟨e.val.1,e.prop.2.1,e.val.2,.inl e.prop.2.2,e.prop.1,t,ht.1,first,eq⟩
  exact .inr ⟨e.val.2,e.prop.2.2,e.val.1,.inl e.prop.2.1,adjacent_symm e.prop.1,
    1-t,by linarith only [ht.2],by linarith,eq.trans (reverse_parameter ..)⟩

#print axioms face_rooms_disjoint
#print axioms ordinary_drawing_subset
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

