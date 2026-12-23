import KiwiLean.R412.SearchMetadataCaseLawTypes
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
attribute [local irreducible] Shape.PreparedRow.toCode program PriceCase.put
theorem lawQuery_build (H:Diagram V E) (rows:Cells n) (o:Fin n) (g:SerialCell h (Fin n)) (sc:g.2.key.Script)
    (raw:List RawLine) (stored orig:PageMeta H g sc) (C:Code (Fin n) H)
    (pr:program (H₀:=H) (edgeVal (rowEdge rows)) o (List.finRange n) List.mem_finRange (inputOf o ⟨g,sc,0⟩)=some C)
    (same:stored=orig) (ok:∀w:Word,flatAdj w=edgeVal (rowEdge rows)→PageClaims w orig raw C):
    lawQuery (h:=h) H n rows o g sc (stored,raw):=by
  intro w e
  have P:program (H₀:=H) (flatAdj w) o (List.finRange n) List.mem_finRange (inputOf o ⟨g,sc,0⟩)=some C:=by rw [e];exact pr
  exact ⟨C,P,same.symm ▸ ok w e⟩
#print axioms lawQuery_build
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
