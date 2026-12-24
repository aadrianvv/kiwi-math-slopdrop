import KiwiLean.R412.SearchStaticPairCells
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter BitWork SparseMeter
universe u v
private theorem mapCell {A:Type u} {B:Type v} (f:A→B) (x:Option A) (u:A) (y:Option B) (b:B)
    (hx:x=some u) (hy:y=some b) (hu:f u=b) : x.map f=y := by
  cases hx;cases hy;exact congrArg some hu
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (read:∀(n:ℕ)(z:SerialCell h (Fin n))(s:z.2.key.Script),Ω n z s→List RawLine)
variable (agree:∀(a:PriceCase h (fixedNamePower h))(s:a.z.2.key.Script)(host:HostPass H a.z.2.key),
    read a.n a.z s (put a s host a.d rfl).1=a.charge.1)
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script) (hr:rows.length≤n^2)
  (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G)
  (hg:G.Connected) (hn:2≤n) (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
attribute [local irreducible] emitFields emitRecord
include agree in
theorem field_projection : (emitFields H put rows o z s hr hz G g hg hn hits F).1.map (read n z s)=
      (emitRecord H rows o z s hr hz G g hits).1 := by
  by_cases y:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z s hz G g y
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    let v:=cooked rows o z t (z.2.key.pegTag r) ht (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t he ht v
    let ok:=fieldHost H rows o z hz y
    exact mapCell (read n z s) (emitFields H put rows o z s hr hz G g hg hn hits F).1 (put a s ok a.d rfl).1
      (emitRecord H rows o z s hr hz G g hits).1 a.charge.1
      (fieldCell H put rows o z s hr hz G g hg hn hits F y r t he ht)
      (rawCell H rows o z s hr hz G g hg hn hits F y r t he ht) (agree a s ok)
  · simp only [emitFields,emitRecord,dite_eq_right y,Option.map_none]
#print axioms field_projection
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
