import KiwiLean.R412.SearchForestRawBits
/-! Read the mathematical source graph directly off its ordinary Boolean
adjacency matrix. Symmetry and zero diagonal are erased properties of the
encoding, not a second graph input. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {n:ℕ}
structure SourceLaws (n:ℕ) (bits:List Bool) : Prop where
  swap : ∀x y:Fin n,flatAdj bits x y=true →flatAdj bits y x=true
  diagonal : ∀x:Fin n,flatAdj bits x x≠true
def sourceGraph (n:ℕ) (bits:List Bool) (L:SourceLaws n bits) : SimpleGraph (Fin n) where
  Adj:=fun x y=>flatAdj bits x y=true
  symm:=⟨fun x y h=>L.swap x y h⟩
  loopless:=⟨fun x=>L.diagonal x⟩
theorem source_is_read (n:ℕ) (bits:List Bool) (L:SourceLaws n bits) :
    Represents (flatAdj bits) (sourceGraph n bits L):=fun _ _=>Iff.rfl
theorem SourceLaws.of_graph (bits:List Bool) (G:SimpleGraph (Fin n)) (g:Represents (flatAdj bits) G) :
    SourceLaws n bits :=
  ⟨fun x y h=>(g y x).mpr ((g x y).mp h).symm,fun x h=>G.loopless.irrefl x ((g x x).mp h)⟩
theorem source_unique (bits:List Bool) (L:SourceLaws n bits) (G:SimpleGraph (Fin n)) (g:Represents (flatAdj bits) G) :
    sourceGraph n bits L=G := by ext x y;exact g x y
#print axioms source_is_read
#print axioms source_unique
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

