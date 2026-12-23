import KiwiLean.R412.SearchMetadataCaseLawTypes
import KiwiLean.R412.SearchStaticCaseProgram
/-! A recovered row and the original program have exactly the one real stored positive payload. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
attribute [local irreducible] fixedNamePower PriceCase.put acceptedLP program Shape.PreparedRow.toCode Shape.prepareRow
set_option backward.isDefEq.respectTransparency true
theorem lawQuery_at (law:CaseLaws H h)(a:PriceCase h (fixedNamePower h))(sc:a.z.2.key.Script)
    (host:HostPass H a.z.2.key)
    (W:a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w):
    lawQuery H a.n a.rows a.o a.z sc ((a.put H sc host a.d rfl).1,a.charge.1):=by
  intro word asGraph
  let : Nonempty a.z.2.key.Cells:=host.2
  obtain ⟨p,hp⟩:=host.1
  let C:=a.w.toCode p sc a.o List.mem_finRange
  let i:Input h (Fin a.n):=inputOf a.o ⟨a.z,sc,0⟩
  have P₀:=accepted_program_at (h:=h) (n:=a.n) (H:=H) (edgeVal (rowEdge a.rows)) a.o i p hp
    (has:=‹Nonempty a.z.2.key.Cells›) a.w W
  have pr:program (H₀:=H) (flatAdj word) a.o (List.finRange a.n) List.mem_finRange i=some C:=by
    rw [asGraph];exact P₀
  have Q:=law a p sc hp word asGraph
  have eq:=a.put_page_eq H sc host a.d rfl p hp
  have back:=congrArg (fun m:PageMeta H a.z sc=>PageClaims word m a.charge.1 C) eq
  exact ⟨C,pr,back.mpr Q⟩
#print axioms lawQuery_at
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
