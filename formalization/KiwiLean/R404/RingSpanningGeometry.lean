import KiwiLean.R398.ArmDomain
/-! # Actual macroscopic cluster multiplicity has a BK tail on any finite board
Count different components, not paths or boundary visits. Each component
meeting both ports provides an independent-coordinate witness in the precise
BK sense. Mutually touching arcs of different probabilities are not assumed
independent. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical
def rimPiece (S:Set Site) (x:Site):Set Site:={y|Walk S x y}
theorem rimPiece_sub (S:Set Site) (x:Site):rimPiece S x⊆S:=fun _ h=>h.target_mem
theorem rimPiece_connected (S:Set Site) (x:Site):∀u∈rimPiece S x,∀v∈rimPiece S x,Walk (rimPiece S x) u v:=by
  intro u xu v xv
  have within {y} (p:Walk S x y):Walk (rimPiece S x) x y:=
    (p.restrict_of_component fun _ f=>f).mono inter_subset_right
  exact (walk_reverse (within xu)).trans (within xv)
theorem rimPiece_overlap {S:Set Site} {x y z:Site}
    (a:z∈rimPiece S x) (b:z∈rimPiece S y):rimPiece S x=rimPiece S y:=by
  have xy:Walk S x y:=a.trans (walk_reverse b)
  ext w
  exact ⟨fun h=>(walk_reverse xy).trans h,fun h=>xy.trans h⟩
def spanningPieces (V E F S:Set Site) (fin:V.Finite):Finset (Set Site):=
  (fin.toFinset.image (rimPiece (S∩V))).filter fun W=>(W∩E).Nonempty ∧ (W∩F).Nonempty
theorem spanningPieces_spec {V E F S X:Set Site} {fin:V.Finite} (x:X∈spanningPieces V E F S fin):
    (∃a∈V,X=rimPiece (S∩V) a) ∧ X⊆S∩V ∧ (∀u∈X,∀v∈X,Walk X u v) ∧ (X∩E).Nonempty ∧ (X∩F).Nonempty:=by
  obtain ⟨y,e,f⟩:=Finset.mem_filter.mp x
  obtain ⟨a,ma,rfl⟩:=Finset.mem_image.mp y
  exact ⟨⟨a,fin.mem_toFinset.mp ma,rfl⟩,rimPiece_sub ..,rimPiece_connected (S∩V) a,e,f⟩
theorem spanningPieces_pairwise {V E F S:Set Site} {fin:V.Finite} {X Y:Set Site}
    (x:X∈spanningPieces V E F S fin) (y:Y∈spanningPieces V E F S fin) (diff:X≠Y):Disjoint X Y:=by
  obtain ⟨u,_,rfl⟩:=(spanningPieces_spec x).1
  obtain ⟨v,_,rfl⟩:=(spanningPieces_spec y).1
  exact disjoint_left.mpr fun _ a b=>diff (rimPiece_overlap a b)
def roomPortCross (V E F:Set Site): Set Config:={ω|∃x∈E,∃y∈F,Walk (openSites ω∩V) x y}
#print axioms spanningPieces_pairwise
end KiwiLean.R398.Arm.Transform.Stop.Peel

