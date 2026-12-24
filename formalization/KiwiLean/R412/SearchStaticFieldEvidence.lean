import KiwiLean.R412.SearchStaticFieldCells
/-! Trace every positive output all the way to its actual preparation,
raw colour/forest sources, complete runs and typed callback. The property
can concern the original geometric Code, not merely a header or tag. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter
universe u
variable {h n:ℕ} {V E:Type} {Ω:FieldMode.{u} h} (H:Diagram V E) (put:FieldPut H Ω)
variable (P:∀ n:ℕ,Cells n→Fin n→(z:SerialCell h (Fin n))→(s:z.2.key.Script)→Ω n z s→Prop)
variable (hit:∀(a:PriceCase h (fixedNamePower h)) (s:a.z.2.key.Script) (ok:HostPass H a.z.2.key),
    a.z.2.key.prepareRow (edgeVal (rowEdge a.rows)) (List.finRange a.n) (clues a.o a.z.2) a.z.1.val=some a.w →
    P a.n a.rows a.o a.z s (put a s ok a.d rfl).1)
include hit in
theorem emitFields_preserves (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (s:z.2.key.Script) (hr:rows.length≤n^2)
    (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n)) (g:Represents (edgeVal (rowEdge rows)) G)
    (hg:G.Connected) (hn:2≤n) (hits:List (SerialHit h (Fin n))) (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
    (x:Ω n z s) (hx:(emitFields H put rows o z s hr hz G g hg hn hits F).1=some x) : P n rows o z s x := by
  by_cases y:(physicalGate H rows o z).1=true
  · obtain ⟨w,W⟩:=gate_row H rows o z s hz G g y
    obtain ⟨r,t,he,ht,_⟩:=accepted_tags rows o z w W
    let v:=cooked rows o z t (z.2.key.pegTag r) ht (gate_row H rows o z s hz G g y)
    let a:=recordCase rows o z hits hr hz G g hg hn F r t he ht v
    rw [emitFields_hit H put rows o z s hr hz G g hg hn hits F y r t he ht] at hx
    have X:(put a s (fieldHost H rows o z hz y) a.d rfl).1=x:=Option.some.inj hx
    rw [←X];exact hit a s _ v.original
  · simp [emitFields,y] at hx
include hit in
theorem printFields_preserves (n:ℕ) (bits:List Bool) (L:SourceLaws n bits) (len:bits.length=n^2) (hn:2≤n)
    (con:(sourceGraph n bits L).Connected) (page:FieldPage Ω n) (hp:page∈(printFields H put bits L len hn con).1)
    (x:Ω n page.1.1 page.1.2.1) (hx:page.2=some x) :
    P n (tapeCells n bits).1 (firstVertex n hn) page.1.1 page.1.2.1 x := by
  let o:=firstVertex n hn;let a:=inputStock h n bits L len hn con
  rw [allFields_cells] at hp
  obtain ⟨c,_,hc⟩:=List.mem_flatMap.mp hp
  rw [scripted_cells] at hc
  obtain ⟨s,_,rfl⟩:=List.mem_map.mp hc
  exact emitFields_preserves H put P hit a.rows o _ s.1 a.cells (a.row _ c.property) _ a.graph con hn c.val.2 (a.tree _ c.property) x hx
#print axioms emitFields_preserves
#print axioms printFields_preserves
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

