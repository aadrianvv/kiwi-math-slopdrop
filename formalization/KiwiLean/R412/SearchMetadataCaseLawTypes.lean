import KiwiLean.R412.SearchTapePageLawTypes
import KiwiLean.R412.SearchStaticSourceProvenance
/-! The predicate on the stored pair keeps its exact slot and original row program. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
def CaseLaws (H:Diagram V E) (h:ℕ):Prop :=
  ∀(a:PriceCase h (fixedNamePower h))(p:Placement H a.z.2.key)(sc:a.z.2.key.Script)
    [Nonempty a.z.2.key.Cells],placementBook H a.z.2.key=some p→∀w:Word,
    flatAdj w=edgeVal (rowEdge a.rows)→PageClaims w (a.expectedPage H sc p) a.charge.1 (a.w.toCode p sc a.o List.mem_finRange)

def lawQuery (H:Diagram V E) (n:ℕ)(rows:Cells n)(o:Fin n)(g:SerialCell h (Fin n))(sc:g.2.key.Script)
    (t:PageMeta H g sc×List RawLine):Prop:=∀w:Word,flatAdj w=edgeVal (rowEdge rows)→
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj w) o (List.finRange n) List.mem_finRange (inputOf o ⟨g,sc,0⟩)=some C ∧ PageClaims w t.1 t.2 C
#print axioms CaseLaws
#print axioms lawQuery
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
