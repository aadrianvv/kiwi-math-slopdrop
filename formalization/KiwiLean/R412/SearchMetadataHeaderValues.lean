import KiwiLean.R412.SearchMetadataHeaders
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
def headerValues (h i m D L:ℕ):Headers:=
  let B:=directions h
  let K:=10^14*(B+1)^8*(extent h)^2*Stretch.allowance 55296 3 m*distanceUnit h i D
  ⟨ScaleTable.depth m B,Perturbation.levels m,Nat.clog 2 (4*m^2),ScaleTable.last m B,
    Tests.blockBits (Nat.clog 2 (K+(B+1)+ScaleTable.base m B*m^2+m^2+L))⟩
private theorem header_ext (a b:Headers) (j:a.j=b.j) (l:a.l=b.l) (w:a.w=b.w) (n:a.N=b.N) (i:a.bits=b.bits):a=b:=by
  cases a;cases b;congr
attribute [local irreducible] headerCalc unaryMul unaryPow ceilingLog distanceUnit Tests.blockBits ScaleTable.last ScaleTable.depth
 theorem headers_values (h i m D L:ℕ): (headers h i m D L).1=headerValues h i m D L:=by
  have P:=headerCalc_val h i (lit (A:=Unit) m) (lit D) (lit L) ()
  exact header_ext (headers h i m D L).1 (headerValues h i m D L) P.1 P.2.1 P.2.2.1 P.2.2.2.1 P.2.2.2.2
#print axioms headers_values
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
open StaticMeter Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {X V E:Type} [Fintype X] [DecidableEq X] {H:Diagram V E} {h D:ℕ} {b:Shape h}
  {g:Adj X} {xs:List X} {c:b.Clues X} (w:b.PreparedRow g xs c D)
theorem rawHeader_values [Nonempty b.Cells] (p:Placement H b) (scr:b.Script) (o:X) (hx:∀x,x∈xs) :
    let S:=headerValues h b.level.val (count (b:=b) (X:=X)) D (Fintype.card w.Label)
    let C:=w.toCode p scr o hx
    S.j=C.j ∧ S.l=C.l ∧ S.w=C.w ∧ S.N=C.N ∧ S.bits=C.bits := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  let m:=count (b:=b) (X:=X)
  let B:=directions h
  let q:=10^14*(B+1)^8*(extent h)^2*Stretch.allowance 55296 3 m*distanceUnit h b.level.val D
  change Tests.blockBits (Nat.clog 2 (q+(B+1)+ScaleTable.base m B*m^2+m^2+Fintype.card w.Label))=
    Tests.blockBits (Nat.clog 2 (q+(B+1)+ScaleTable.base m B*m^2+Fintype.card (Fin (m^2))+Fintype.card w.Label))
  rw [Fintype.card_fin]
#print axioms rawHeader_values
end KiwiLean.R412.Routing.Diagram.Search.Shape.PreparedRow
