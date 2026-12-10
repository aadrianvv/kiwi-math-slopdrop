module

public import KiwiLean.Wave45_5Planar
public import KiwiLean.Wave45_5Join
public import KiwiLean.Wave45_5Layers

@[expose] public section
namespace KiwiLean.Wave45_5

open SimpleGraph
open scoped Sym2
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Restrict an actual drawing along a vertex-injective graph homomorphism. -/
theorem drawing_of_injective_hom (f : G →g H) (hf : Function.Injective f)
    (hd : HasStraightLineDrawing H) : HasStraightLineDrawing G := by
  obtain ⟨D⟩ := hd
  refine ⟨⟨D.point ∘ f, D.injective.comp hf, ?_, ?_⟩⟩
  · intro a b hab c hc
    exact (D.vertex_on_edge _ _ (f.map_adj hab) _ hc).imp (fun h => hf h) (fun h => hf h)
  · intro a b c d hab hcd hne z hz hw
    have h : s(f a,f b) ≠ s(f c,f d) := fun eq =>
      hne (Sym2.map.injective hf eq)
    obtain ⟨v,hv,hw',hz'⟩ := D.edge_intersection _ _ _ _ (f.map_adj hab) (f.map_adj hcd) h _ hz hw
    rcases hv with rfl | rfl
    · exact ⟨a,.inl rfl,hw'.imp (fun h => hf h) (fun h => hf h),hz'⟩
    · exact ⟨b,.inr rfl,hw'.imp (fun h => hf h) (fun h => hf h),hz'⟩

theorem drawing_induce (hd : HasStraightLineDrawing G) (s : Set V) :
    HasStraightLineDrawing (G.induce s) :=
  drawing_of_injective_hom (⟨Subtype.val, fun h => h⟩ : G.induce s →g G) Subtype.val_injective hd

/-- Euler's edge inequality for finite simple planar graphs, including its
trivial refinements at orders below three. -/
def PlanarEuler : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    HasStraightLineDrawing G → G.edgeFinset.card ≤ planarCap (Fintype.card V)

/-- A finite one-point union of planar components is planar. The identified
vertex is fixed by the construction; no edge count or specialty is assumed. -/
def ComponentJoinPlanar : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HasStraightLineDrawing G → HasStraightLineDrawing (joinedGraph G)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem inside_card_eq_induce (X : Finset V) :
    (insideEdges G X).card = (G.induce (X : Set V)).edgeFinset.card := by
  classical
  let T := G.induce (X : Set V)
  let f : X → V := Subtype.val
  have he : insideEdges G X = T.edgeFinset.image (Sym2.map f) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
      constructor
      · intro h
        obtain ⟨hab,ha,hb⟩ := (mem_insideEdges_mk G X a b).mp h
        exact Finset.mem_image.mpr ⟨s(⟨a,ha⟩,⟨b,hb⟩),SimpleGraph.mem_edgeFinset.mpr hab,rfl⟩
      · intro h
        obtain ⟨e,he,eq⟩ := Finset.mem_image.mp h
        induction e using Sym2.ind with | _ u v =>
          have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact (mem_insideEdges_mk _ _ _ _).mpr ⟨huv,u.property,v.property⟩
          · exact (mem_insideEdges_mk _ _ _ _).mpr ⟨huv.symm,v.property,u.property⟩
  rw [he,Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

theorem eulerCap_of_drawing (eu : PlanarEuler) (hd : HasStraightLineDrawing G) : EulerCap G := by
  intro X
  rw [inside_card_eq_induce]
  simpa using eu _ _ (drawing_induce hd (X : Set V))

#print axioms drawing_of_injective_hom
#print axioms eulerCap_of_drawing
end KiwiLean.Wave45_5
