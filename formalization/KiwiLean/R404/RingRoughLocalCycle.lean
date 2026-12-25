import KiwiLean.R404.TriangularStarNeighborhoodCircuit
/-! # A genuine local arm that misses its wall is surrounded by a locally opposite-colour cycle
The cycle is in the *original* board. Its vertices need only be dark on the
chosen observation cap; outside that cap they need not have prescribed colours. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set
open scoped Classical
def capBrightPiece (V H:Set Site) (ω:Config) (x:Site):Set Site:={z|Walk ((openSites ω∩V)∩H) x z}
theorem original_missed_wall_cycle {V H B:Set Site} (fin:V.Finite) {ω:Config} {x:Site}
  (on:x∈(openSites ω∩V)∩H) (bank:∀a∈V∩H,∀v∉V,adjacent a v→a∈B)
  (miss:∀a∈B,¬Walk (openSites ω∩V) x a):
  ∃C:LatticeCycle,C.Surrounds x ∧ capBrightPiece V H ω x ⊆ C.inside x ∧
    C.vertices⊆V ∧ ∀v∈C.vertices,v∈H→ω v=false :=by
  classical
  let A:=capBrightPiece V H ω x
  have asub:A⊆V:=fun _ h=>(Walk.target_mem h).1.2
  have finite:A.Finite:=fin.subset asub
  have root:x∈A:=Walk.refl on
  obtain ⟨n,box⟩:= (finite.image (latticeDist x)).bddAbove
  have boundary {a v:Site} (aa:a∈A) (adj:adjacent a v):v∈V:=by
    by_contra out
    have mem:=Walk.target_mem aa
    exact miss a (bank a ⟨mem.1.2,mem.2⟩ v out adj) (aa.mono inter_subset_left)
  have conv (a:Site) (h:a∈A):Walk A x a:=
    (Walk.restrict_of_component h (V:=A) fun _ q=>q).mono inter_subset_right
  have box':(finite.toFinset:Set Site)⊆boxAround x n:=by
    rw [Set.Finite.coe_toFinset]
    intro a ha
    exact box (mem_image_of_mem _ ha)
  obtain ⟨C,circ,wrap,fill,_⟩:=exists_simple_exterior_neighborhood_cycle finite.toFinset
    (by simpa only [Set.Finite.mem_toFinset] using root) box'
    (by simpa only [Set.Finite.mem_toFinset,Set.Finite.coe_toFinset] using conv)
  rw [Set.Finite.coe_toFinset] at circ fill
  refine ⟨C,wrap,fill,?_,?_⟩
  · intro v cv
    obtain ⟨_,a,aa,adj⟩:=circ cv
    exact boundary aa adj
  intro v cv hv
  obtain ⟨off,a,aa,adj⟩:=circ cv
  cases col:ω v with
  | false=>rfl
  | true=>exact (off (aa.tail adj ⟨⟨col,boundary aa adj⟩,hv⟩)).elim
#print axioms original_missed_wall_cycle
end KiwiLean.R404.Triangular
