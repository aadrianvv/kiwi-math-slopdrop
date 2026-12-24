import KiwiLean.R404.Dec24SchoenfliesLatticeCycle
import KiwiLean.R404.TriangularOuterFaceBridge
import Schoenflies.FaceCyclesLand

/-! Native face-cycle theorem applied to the literal induced triangular
lattice drawing. The chart transports actual point sets, connected
components, and frontiers. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph
open scoped Classical

theorem arc_to_trace {W : Set Site} {e : Edge} (he : e ∈ E(induced W)) {p : DPlane}
    (hp : p ∈ Graph.edgeArc draw e) : chart p ∈ latticeGraphTrace W := by
  have hv := edge_mem_iff_valid.mp he
  rw [edgeArc_eq] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  rw [chart.apply_symm_apply]
  exact mem_iUnion.mpr ⟨⟨e,hv.1,hv.2.1,hv.2.2.1⟩,hx⟩

theorem pointSet_eq_preimage {W : Set Site} (hc : (induced W).IsTwoConnected) :
    Graph.pointSet (induced W) draw = chart ⁻¹' latticeGraphTrace W := by
  ext p
  constructor
  · intro hp
    rcases hp with hp|hp
    · obtain ⟨a,ha,rfl⟩ := hp
      have hav : point a ∈ V(induced W) := mem_image_of_mem point ha
      obtain ⟨w,hw,hn,_⟩ := hc.hasThreeVertices.exists_ne_ne (point a) (point a)
      obtain ⟨D,hD⟩ := hc.connected.exists_isPath hav hw
      have hc' : ∃ e, (induced W).Inc e (point a) := by
        cases hD with
        | nil _ => exact (hn rfl).elim
        | cons hl _ _ => exact ⟨_,hl.inc_left⟩
      obtain ⟨e,v,hl⟩ := hc'
      have mem : point a ∈ Graph.edgeArc draw e := by
        rw [edgeArc_eq]
        refine ⟨sitePoint a,?_,rfl⟩
        rcases hl.2 with ⟨h,_⟩|⟨h,_⟩
        · rw [point_injective h]; exact ⟨0,by norm_num, (edgePoint_zero _ _).symm⟩
        · rw [point_injective h]; exact ⟨1,by norm_num, (edgePoint_one _ _).symm⟩
      exact arc_to_trace hl.edge_mem mem
    · obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
      exact arc_to_trace he hp
  · intro hp
    obtain ⟨e,he⟩ := mem_iUnion.mp hp
    have H := e.property
    rcases preferred_total (adjacent_ne H.2.2) with pref|pref
    · let k : Edge := e.val
      have hv : valid W k := ⟨H.1,H.2.1,H.2.2,pref⟩
      apply Graph.edgeArc_subset_pointSet (edge_mem_iff_valid.mpr hv)
      rw [edgeArc_eq]
      exact ⟨chart p,he,chart.symm_apply_apply p⟩
    · let k : Edge := (e.val.2,e.val.1)
      have hv : valid W k := ⟨H.2.1,H.1,adjacent_symm H.2.2,pref⟩
      apply Graph.edgeArc_subset_pointSet (edge_mem_iff_valid.mpr hv)
      rw [edgeArc_eq,edgeImage_symm]
      exact ⟨chart p,he,chart.symm_apply_apply p⟩

private theorem connectedComponentIn_eq_pathComponentIn_open {U : Set Plane} (hu : IsOpen U) {a : Plane} (ha : a ∈ U) :
    connectedComponentIn U a = pathComponentIn U a := by
  let C := pathComponentIn U a
  have hC : IsOpen C := hu.pathComponentIn a
  have hD : IsOpen (U \ C) := by
    have E : U \ C = ⋃ z : {z : Plane // z ∈ U \ C}, pathComponentIn U z.val := by
      ext y
      constructor
      · intro hy
        exact mem_iUnion.2 ⟨⟨y,hy⟩,mem_pathComponentIn_self hy.1⟩
      · intro hy
        obtain ⟨z,hz⟩ := mem_iUnion.1 hy
        refine ⟨pathComponentIn_subset hz,?_⟩
        intro hyC
        exact z.property.2 ((show JoinedIn U a y from hyC).trans (show JoinedIn U z.val y from hz).symm)
    rw [E]
    exact isOpen_iUnion (fun _ => hu.pathComponentIn _)
  have dis : Disjoint C (U \ C) := disjoint_sdiff_right
  have H : connectedComponentIn U a ⊆ C := by
    apply (isPreconnected_connectedComponentIn (F := U) (x := a)).subset_left_of_subset_union hC hD dis
    · intro y hy
      have hU := connectedComponentIn_subset U a hy
      by_cases hyC : y ∈ C
      · exact Or.inl hyC
      · exact Or.inr ⟨hU,hyC⟩
    · exact ⟨a,mem_connectedComponentIn ha,mem_pathComponentIn_self ha⟩
  exact H.antisymm ((IsPathConnected.isConnected (isPathConnected_pathComponentIn ha)).isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self ha) pathComponentIn_subset)

theorem simpleOuterFaceBoundary_native : SimpleOuterFaceBoundary := by
  intro W z r hW hBox hcard hc
  let : (induced W).Finite := induced_finite hW
  have two := induced_twoConnected hW hcard hc
  have G := Graph.face_cycles' (draw_isDrawing W) (fun e _ => edgeArc_polygonal e) two
  have hp := pointSet_eq_preimage two
  let a := point (exteriorAnchor z r)
  have ha0 : chart a = sitePoint (exteriorAnchor z r) := chart.apply_symm_apply _
  have ha : a ∈ Graph.exterior (induced W) draw := by
    unfold Graph.exterior
    rw [hp]
    change chart a ∉ latticeGraphTrace W
    rw [ha0]
    exact fun h => exteriorAnchor_notMem_box z r ((sitePoint_mem_planeBox_iff z _ r).mp
      (latticeGraphTrace_subset_planeBox hBox h))
  obtain ⟨e,u,v,D,cyc⟩ := G a ha
  obtain ⟨C,hCW,hC⟩ := cycle_readback cyc.isCycle
  have extImage : chart '' Graph.exterior (induced W) draw = (latticeGraphTrace W)ᶜ := by
    unfold Graph.exterior
    rw [hp,← preimage_compl,chart.image_preimage]
  have faceImage : chart '' Graph.face (induced W) draw a = latticeOuterFace W z r := by
    unfold Graph.face latticeOuterFace
    rw [chart.image_connectedComponentIn ha,extImage,ha0]
    apply connectedComponentIn_eq_pathComponentIn_open (isClosed_latticeGraphTrace hW).isOpen_compl
    exact fun h => exteriorAnchor_notMem_box z r ((sitePoint_mem_planeBox_iff z _ r).mp
      (latticeGraphTrace_subset_planeBox hBox h))
  refine ⟨C,hCW,?_⟩
  have f := congrArg (fun S : Set DPlane => chart '' S) cyc.frontier_eq
  rw [chart.image_frontier,faceImage,←hC,Set.image_image] at f
  simp only [Homeomorph.apply_symm_apply,Set.image_id'] at f
  exact f.symm

#print axioms simpleOuterFaceBoundary_native
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
