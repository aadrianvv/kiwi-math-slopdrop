import KiwiLean.R404.TriangularPlanarEdges
import KiwiLean.R404.TriangularReservoirAtoms
import Mathlib.Topology.Connected.PathConnected

/-! R404: turn actual simple triangular lattice cycles into the
deterministic edge separators used by the reservoir geometry. This
uses no Jordan theorem: the inside is the plane path component of the
center off the trace; the contour's enclosing and annular properties
are what the planar circuit construction must furnish. -/

noncomputable section

open Set
open scoped Classical

namespace KiwiLean.R404.Triangular

/-- Finite ordinary simple cycle, written with duplicated terminal
vertex. The index convention uses order+1 edges. -/
structure LatticeCycle where
  order : ℕ
  vertex : Fin (order+2) → Site
  closes : vertex (Fin.last (order+1)) = vertex 0
  simple : Function.Injective (fun i : Fin (order+1) => vertex i.castSucc)
  edge : ∀ i : Fin (order+1), adjacent (vertex i.castSucc) (vertex i.succ)

namespace LatticeCycle

variable (C : LatticeCycle)

def edges : Finset (Site × Site) :=
  Finset.univ.image (fun i : Fin (C.order+1) => (C.vertex i.castSucc,C.vertex i.succ))

def vertices : Set Site := Set.range C.vertex

theorem adjacent_of_mem_edges {e : Site × Site} (he : e ∈ C.edges) : adjacent e.1 e.2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact C.edge i

theorem edge_endpoints_mem_vertices {e : Site × Site} (he : e ∈ C.edges) :
    e.1 ∈ C.vertices ∧ e.2 ∈ C.vertices := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact ⟨⟨i.castSucc,rfl⟩,⟨i.succ,rfl⟩⟩

/-- The polygonal trace, using its literal straight unit edges. -/
def trace : Set Plane := ⋃ e : C.edges, edgeImage e.val.1 e.val.2

theorem sitePoint_mem_trace {x : Site} (hx : x ∈ C.vertices) :
    sitePoint x ∈ C.trace := by
  obtain ⟨i,rfl⟩ := hx
  refine Fin.lastCases ?_ (fun j => ?_) i
  · let e : Site × Site := (C.vertex (Fin.last C.order).castSucc,C.vertex (Fin.last C.order).succ)
    have he : e ∈ C.edges := Finset.mem_image.mpr ⟨Fin.last C.order,Finset.mem_univ _,rfl⟩
    apply mem_iUnion.mpr
    refine ⟨⟨e,he⟩,⟨1,by norm_num,?_⟩⟩
    apply Prod.ext <;> simp [e,edgePoint,sitePoint,Fin.succ_last]
  · let e : Site × Site := (C.vertex j.castSucc,C.vertex j.succ)
    have he : e ∈ C.edges := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    apply mem_iUnion.mpr
    exact ⟨⟨e,he⟩,⟨0,by norm_num,by simp [e,edgePoint,sitePoint]⟩⟩

def inside (center : Site) : Set Site :=
  {x | JoinedIn C.traceᶜ (sitePoint center) (sitePoint x)}

theorem inside_disjoint_vertices (center : Site) : Disjoint (C.inside center) C.vertices := by
  apply Set.disjoint_left.mpr
  intro x hx hv
  exact (JoinedIn.target_mem hx) (C.sitePoint_mem_trace hv)

/-- This is the actual graph separator condition: a triangular edge
leaving the inside either lands on the cycle or would give a straight
path in the complement, contradicting departure from the component. -/
theorem adjacent_leave_inside {center x y : Site} (hx : x ∈ C.inside center)
    (hxy : adjacent x y) (hy : y ∉ C.inside center) : y ∈ C.vertices := by
  by_contra yn
  have xn : x ∉ C.vertices := Set.disjoint_left.mp (C.inside_disjoint_vertices center) hx
  have hEdge : edgeImage x y ⊆ C.traceᶜ := by
    intro z hz htrace
    obtain ⟨e,he⟩ := mem_iUnion.mp htrace
    obtain ⟨v,hv,he'⟩ := adjacent_edge_images_nonempty_implies_common_site
      hxy (C.adjacent_of_mem_edges e.property) ⟨z,hz,he⟩
    have hve : v ∈ C.vertices := by
      have hh := C.edge_endpoints_mem_vertices e.property
      simp only [mem_insert_iff,mem_singleton_iff] at he'
      rcases he' with he' | he'
      · exact he'.symm ▸ hh.1
      · exact he'.symm ▸ hh.2
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact xn hve
    · exact yn hve
  have hline : JoinedIn C.traceᶜ (sitePoint x) (sitePoint y) := by
    have hc : Continuous (edgePoint x y) := by unfold edgePoint; fun_prop
    apply JoinedIn.ofLine hc.continuousOn
    · simp [edgePoint,sitePoint]
    · apply Prod.ext <;> simp [edgePoint,sitePoint]
    · rintro z ⟨t,ht,rfl⟩
      exact hEdge ⟨t,ht,rfl⟩
  exact hy (JoinedIn.trans hx hline)

theorem walk_vertices {x y : Site} (hx : x ∈ C.vertices) (hy : y ∈ C.vertices) :
    Walk C.vertices x y := by
  have hw (i : Fin (C.order+2)) : Walk C.vertices (C.vertex 0) (C.vertex i) :=
    Fin.induction (Walk.refl ⟨0,rfl⟩) (fun j h => h.tail (C.edge j) ⟨j.succ,rfl⟩) i
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  exact (hw i).symm.trans (hw j)

end LatticeCycle

/-- Pairwise disjoint containing boxes and the origin being outside
suffice to upgrade genuine polygonal cycles to the reservoir layout.
No rerouting or volume identity is included as a premise. -/
def contourReservoirGeometry {ι : Type*} (C : ι → LatticeCycle)
    (centers : ι → Site) (region : ι → Set Site)
    (hdis : Pairwise (fun i j => Disjoint (region i) (region j)))
    (hInside : ∀ i, (C i).inside (centers i) ⊆ region i)
    (hVertices : ∀ i, (C i).vertices ⊆ region i)
    (hOrigin : ∀ i, (0 : Site) ∉ region i) : ReservoirGeometry ι where
  interior := fun i => (C i).inside (centers i)
  boundary := fun i => (C i).vertices
  disjoint := fun _ _ hij => (hdis hij).mono (hInside _) (hInside _)
  boundary_visible := fun i j => by
    by_cases h : i = j
    · subst j
      exact ((C i).inside_disjoint_vertices (centers i)).symm
    · exact (hdis h).mono (hVertices i) (hInside j)
  separates := fun i _ _ hi he hj => (C i).adjacent_leave_inside hi he hj
  connected := fun i _ _ hx hy => (C i).walk_vertices hx hy
  origin_visible := fun i hx => hOrigin i (hInside i hx)

#print axioms LatticeCycle.adjacent_leave_inside
#print axioms contourReservoirGeometry

end KiwiLean.R404.Triangular
