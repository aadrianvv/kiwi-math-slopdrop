import KiwiLean.R404.TriangularAnnularCandidate

/-! No boundary smoothness or conformal estimate enters the size of a
physical anchoring circuit. Its bounded inside contains a whole lattice
box, hence its own vertices cannot fit in a translated smaller box. -/
noncomputable section
open Set
open scoped Classical
namespace KiwiLean.R404.Triangular

theorem LatticeCycle.inside_subset_shifted_box {C:LatticeCycle} {c z:Site} {r:ℕ}
    (sur:C.Surrounds c) (small:C.vertices⊆boxAround z r):C.inside c⊆boxAround z r:=by
  intro x hx
  by_contra outside
  obtain ⟨L,hL⟩:=sur.2
  obtain ⟨y,far,path⟩:=LatticeCycle.exists_walk_outside_box outside (latticeDist z c+L)
  have inside:=C.inside_of_walk_disjoint_vertices hx path (Set.disjoint_left.mpr fun _ e q=>e (small q))
  exact far ((latticeDist_triangle z c y).trans (Nat.add_le_add_left (hL inside) _))

theorem AnnularCandidate.wide {c:Site} {n t:ℕ} (C:AnnularCandidate c n) (size:20≤n)
    (room:4*(t+1)<n/4):∃a∈C.boundary,∃b∈C.boundary,2*(t+1)<latticeDist a b:=by
  let a:=C.val.vertex 0
  have ha:a∈C.boundary:=⟨0,rfl⟩
  refine ⟨a,ha,?_⟩
  by_contra! h
  have low:C.inside⊆boxAround a (2*(t+1)):=C.val.inside_subset_shifted_box C.property.1 (fun z hz=>h z hz)
  let y:Site:=(c.1+(n/4:ℕ),c.2)
  have span:latticeDist c y=n/4:=by simp [y,latticeDist,siteRadius,-Int.natCast_ediv]
  have cy:y∈C.inside:=C.inner_box_inside size (show latticeDist c y≤n/4 from span.le)
  have cc:=low (C.val.center_mem_inside C.property.1.1)
  have yy:=low cy
  change latticeDist a c≤2*(t+1) at cc
  change latticeDist a y≤2*(t+1) at yy
  have tr:=latticeDist_triangle c a y
  rw [span,latticeDist_comm c a] at tr;omega

#print axioms LatticeCycle.inside_subset_shifted_box
#print axioms AnnularCandidate.wide
end KiwiLean.R404.Triangular
