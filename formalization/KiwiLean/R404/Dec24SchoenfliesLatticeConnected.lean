import KiwiLean.R404.Dec24SchoenfliesLatticeGraph
import KiwiLean.R404.TriangularBiconnectedContours
import Schoenflies.Graph.TwoConnected

/-! Connectedness of the donor graph is transported from literal finite
lattice walks, including actual vertex deletion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Graph Relation
open scoped Classical

theorem induced_finite {W : Set Site} (hW : W.Finite) : (induced W).Finite := by
  refine ⟨hW.image point,(hW.prod hW).subset ?_⟩
  intro e he
  have hv := edge_mem_iff_valid.mp he
  exact ⟨hv.1,hv.2.1⟩

theorem exists_link {W : Set Site} {x y : Site} (hx : x ∈ W) (hy : y ∈ W)
    (ha : adjacent x y) : ∃ e, (induced W).IsLink e (point x) (point y) := by
  rcases preferred_total (adjacent_ne ha) with h|h
  · exact ⟨(x,y),canonicalLink ⟨hx,hy,ha,h⟩⟩
  · exact ⟨(y,x),(canonicalLink ⟨hy,hx,adjacent_symm ha,h⟩).symm⟩

theorem reaches_of_latticeWalk {W : Set Site} {G : Graph DPlane Edge}
    (hv : ∀ x ∈ W, point x ∈ V(G))
    (he : ∀ x ∈ W, ∀ y ∈ W, adjacent x y → ∃ e, G.IsLink e (point x) (point y))
    {a b : Site} (h : Walk W a b) : G.Reaches (point a) (point b) := by
  rcases h with ⟨ha,path⟩
  have both : b ∈ W ∧ G.Reaches (point a) (point b) := by
    induction path with
    | refl => exact ⟨ha,Reaches.refl (hv a ha)⟩
    | tail _ step ih =>
      obtain ⟨e,hl⟩ := he _ ih.1 _ step.2 step.1
      exact ⟨step.2,ih.2.trans (Reaches.of_isLink hl)⟩
  exact both.2

theorem induced_reaches_of_latticeWalk {W : Set Site} {a b : Site} (h : Walk W a b) :
    (induced W).Reaches (point a) (point b) :=
  reaches_of_latticeWalk (fun _ hx => mem_image_of_mem point hx) (fun _ hx _ hy ha => exists_link hx hy ha) h

theorem induced_twoConnected {W : Set Site} (hW : W.Finite) (hcard : 3 ≤ W.ncard)
    (hc : ConnectedAfterDeletion W) : (induced W).IsTwoConnected := by
  have h3 : (induced W).HasThreeVertices := by
    apply (hasThreeVertices_iff_ncard (hW.image point)).2
    change 3 ≤ (point '' W).ncard
    rw [point_injective.injOn.ncard_image]
    exact hcard
  have conn : (induced W).Connected := by
    obtain ⟨a,ha,b,hb,c,hc',_,_,_⟩ := h3
    refine ⟨⟨a,ha⟩,?_⟩
    rintro u ⟨x,hx,rfl⟩ v ⟨y,hy,rfl⟩
    obtain ⟨w,⟨q,hq,rfl⟩,nqx,nqy⟩ := h3.exists_ne_ne (point x) (point y)
    exact induced_reaches_of_latticeWalk ((hc q x ⟨hx,fun h => nqx (congrArg point h).symm⟩
      y ⟨hy,fun h => nqy (congrArg point h).symm⟩).mono diff_subset)
  refine ⟨h3,conn,?_⟩
  rintro z ⟨q,hq,rfl⟩
  let G := (induced W).deleteVerts {point q}
  have toV (x : Site) (hx : x ∈ W \ ({q} : Set Site)) : point x ∈ V(G) := by
    rw [show G = (induced W).deleteVerts {point q} from rfl,vertexSet_deleteVerts]
    exact ⟨mem_image_of_mem point hx.1,fun h => hx.2 (point_injective h)⟩
  have toE (x : Site) (hx : x ∈ W \ ({q} : Set Site)) (y : Site) (hy : y ∈ W \ ({q} : Set Site))
      (ha : adjacent x y) : ∃ e, G.IsLink e (point x) (point y) := by
    obtain ⟨e,h⟩ := exists_link hx.1 hy.1 ha
    exact ⟨e,(deleteVerts_isLink _ _).2 ⟨h,fun hx' => hx.2 (point_injective hx'),fun hy' => hy.2 (point_injective hy')⟩⟩
  obtain ⟨w,⟨a,ha,rfl⟩,hn,_⟩ := h3.exists_ne_ne (point q) (point q)
  refine ⟨⟨point a,toV a ⟨ha,fun h => hn (congrArg point h)⟩⟩,?_⟩
  intro u hu v hv
  rw [show G = (induced W).deleteVerts {point q} from rfl,vertexSet_deleteVerts] at hu hv
  obtain ⟨⟨x,hx,rfl⟩,hxu⟩ := hu
  obtain ⟨⟨y,hy,rfl⟩,hyv⟩ := hv
  exact reaches_of_latticeWalk toV toE (hc q x ⟨hx,fun h => hxu (congrArg point h)⟩ y ⟨hy,fun h => hyv (congrArg point h)⟩)

#print axioms induced_twoConnected
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
