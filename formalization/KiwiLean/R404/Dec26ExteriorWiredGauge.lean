import KiwiLean.R404.Dec26RectangleGauge
import KiwiLean.R404.Dec26InteriorContour

/-! The imposed white collar is not a random arm. Every exterior loop
has zero DIFFERENCE of its windings about any two interior anchors,
so its excursions can be spliced through one deterministic port with
a single-valued gauge. This holds for arbitrary graph walks, including
self-intersections and as many trips around the board as desired. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph PlaneCell GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem winding_vanishes_off_connector {S U:Set Site}{x y a:Site}
    (join:Walk U x y)(apart:Disjoint U S)(p:latticeWalkGraph.Walk a a)
    (openP:∀z∈p.support,z∈S):differenceScan p x y=0:=by
  by_contra no
  obtain ⟨C,b,q,_,vertices,trace,_,neq⟩:=exists_differential_winding_simple_trace p openP no
  have off:=apart.mono_right vertices
  have hw:=C.inside_of_walk_disjoint_vertices (C.center_mem_inside
    (fun hx=>disjoint_left.mp off join.1 hx)) join off
  let L:=loop q
  have eq:L.trace=C.trace := (loop_trace q).trans trace.symm
  have hJ:JoinedIn L.traceᶜ (sitePoint x) (sitePoint y):=eq.symm ▸ hw
  have read (z:Site)(away:sitePoint z∉L.trace):planarWinding L (sitePoint z)=scan q z.1 z.2:=by
    rw [planarWinding_eq_on_cell (C:=PlaneCell.lower z.1 z.2) away (by simp [sitePoint,PlaneCell.region])]
    exact loop_scan q _ _
  exact neq (sub_eq_zero.mpr ((read x hJ.source_mem).symm.trans
    ((planarWinding_eq_of_joined hJ).trans (read y hJ.target_mem))))

theorem differential_from_edge_potential (S:Set Site)(x y:Site)(g:Site→ℤ)
    (edges:∀a b,a∈S→b∈S→adjacent a b→differentialRay x y a b=g b-g a)
    {a b:Site}(p:latticeWalkGraph.Walk a b)(inside:∀z∈p.support,z∈S):
    differenceScan p x y=g b-g a:=by
  induction p with
  | nil => simp [differenceScan,scan,SimpleGraph.Walk.darts]
  | @cons a b c e q ih =>
    have tail:∀z∈q.support,z∈S:=fun z hz=>inside z (List.mem_cons_of_mem a hz)
    have step:=edges a b (inside a (.head _)) (tail b q.start_mem_support) e
    have split:differenceScan (.cons e q) x y=differentialRay x y a b+differenceScan q x y:=by
      simp only [differenceScan,differentialRay,scan,SimpleGraph.Walk.darts,List.map_cons,List.sum_cons]
      omega
    rw [split,step,ih tail]
    omega

/-- Two arbitrary points on the actual one-site-thick collar are
connected without ever using a random site of the rectangular board. -/
theorem whole_collar_connected (D:Rect)(wide:D.xlo≤D.xhi)(tall:D.ylo≤D.yhi)
    {a b:Site}(ma:a∈(D.grow 1).sites \ D.sites)(mb:b∈(D.grow 1).sites \ D.sites):
    Walk ((D.grow 1).sites \ D.sites) a b:=by
  let S:=(D.grow 1).sites \ D.sites
  let X:=Icc (D.xlo-1) (D.xhi+1)
  let Y:=Icc (D.ylo-1) (D.yhi+1)
  let corner:Site:=(D.xlo-1,D.ylo-1)
  have xl:D.xlo-1∈X:=⟨le_rfl,by omega⟩
  have yl:D.ylo-1∈Y:=⟨le_rfl,by omega⟩
  have row {u v w:ℤ}(uw:u∈X)(vw:v∈X)(wy:w∈Y)(extY:¬(D.ylo≤w ∧ w≤D.yhi)):
      Walk S (u,w) (v,w):=by
    apply (walk_integer_row (show w∈({w}:Set ℤ) from rfl) uw vw).mono
    rintro ⟨s,t⟩ ⟨sx,eq⟩
    change t=w at eq
    subst t
    change (_≤s ∧ s≤_ ∧ _≤w ∧ w≤_) ∧ ¬(_≤s ∧ s≤_ ∧ _≤w ∧ w≤_)
    dsimp only [Rect.grow]
    exact ⟨⟨sx.1,sx.2,wy.1,wy.2⟩,fun h=>extY h.2.2⟩
  have col {u v w:ℤ}(ux:u∈X)(vy:v∈Y)(wy:w∈Y)(extX:¬(D.xlo≤u ∧ u≤D.xhi)):
      Walk S (u,v) (u,w):=by
    apply (walk_integer_column (show u∈({u}:Set ℤ) from rfl) vy wy).mono
    rintro ⟨s,t⟩ ⟨eq,ty⟩
    change s=u at eq
    subst s
    change (_≤u ∧ u≤_ ∧ _≤t ∧ t≤_) ∧ ¬(_≤u ∧ u≤_ ∧ _≤t ∧ t≤_)
    dsimp only [Rect.grow]
    exact ⟨⟨ux.1,ux.2,ty.1,ty.2⟩,fun h=>extX ⟨h.1,h.2.1⟩⟩
  have reach {z:Site}(mz:z∈S):Walk S z corner:=by
    obtain ⟨s,t⟩:=z
    change (_≤s ∧ s≤_ ∧ _≤t ∧ t≤_) ∧ ¬(_≤s ∧ s≤_ ∧ _≤t ∧ t≤_) at mz
    have sx:s∈X:=⟨mz.1.1,mz.1.2.1⟩
    have ty:t∈Y:=mz.1.2.2
    by_cases west: D.xlo≤s ∧ s≤D.xhi
    · have off:¬(D.ylo≤t ∧ t≤D.yhi):=fun h=>mz.2 ⟨west.1,west.2,h⟩
      exact (row sx xl ty off).trans (col xl ty yl (by omega))
    exact (col sx ty yl west).trans (row sx xl yl (by omega))
  exact (reach ma).trans (reach mb).symm

theorem exterior_wired_gauge (D:Rect){x y:Site}(hx:x∈D.sites)(hy:y∈D.sites):
    let S:=(D.grow 1).sites \ D.sites
    ∃g:Site→ℤ, (∀a b (p:latticeWalkGraph.Walk a b),(∀z∈p.support,z∈S)→differenceScan p x y=g b-g a) ∧
      ∀a∈S,∀b∈S,∃p:latticeWalkGraph.Walk a b,∀z∈p.support,z∈S:=by
  let S:=(D.grow 1).sites \ D.sites
  have path:Walk D.sites x y:=by
    have form:D.sites=Icc D.xlo D.xhi ×ˢ Icc D.ylo D.yhi:=by
      ext ⟨u,v⟩
      change (_∧_∧_∧_) ↔ ((_∧_)∧(_∧_))
      tauto
    rw [form] at hx hy ⊢
    exact (walk_integer_row hx.2 hx.1 hy.1).trans (walk_integer_column hy.1 hx.2 hy.2)
  have d:Disjoint D.sites S:=disjoint_left.mpr fun _ h q=>q.2 h
  obtain ⟨g,hs⟩:=exists_potential_if_no_differential_winding_walk S x y
    (fun _ q h=>winding_vanishes_off_connector path d q h)
  refine ⟨g,fun _ _ q h=>differential_from_edge_potential S x y g hs q h,?_⟩
  intro u m v n
  exact graph_path_of_walk (whole_collar_connected D (hx.1.trans hx.2.1) (hx.2.2.1.trans hx.2.2.2) m n)

#print axioms winding_vanishes_off_connector
#print axioms exterior_wired_gauge
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
