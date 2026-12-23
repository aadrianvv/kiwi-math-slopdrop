import KiwiLean.R412.SearchStaticRecoveredRow
import KiwiLean.R412.SearchStaticSourceBudgets
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
def recordCase (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n)))
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
    (r:z.2.key.Nodes) (t:TagTable z.2.key n) (he:(Executable.rawNodes z.2.key).head?=some r)
    (ht:(tagCells rows o z).1=some t) (v:Recovered rows o z t (z.2.key.pegTag r)) : PriceCase h (fixedNamePower h) :=
  ⟨n,o,rows,z,t,z.2.key.pegTag r,v.w,v.tag,realCap rows o z hr hz r t he ht v,hits,G,g,hg,hn,hr,hz,
    physical_table_length rows o z t ht,F⟩
#print axioms recordCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
