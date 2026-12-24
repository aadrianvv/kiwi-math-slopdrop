import KiwiLean.R412.SearchStaticCaseRecord
section
/-! An actual total per-record rendering algorithm. Failed candidates emit
no LP; successful ones construct the row from physical tag scans, then use
the entire signed-word writer. Only fixed-host advice is nonuniform. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 65000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork
variable {h n:ℕ} {V E:Type}
attribute [local irreducible] acceptedLP
namespace PriceCase
def chargedWords {k:ℕ} (a:PriceCase h k):List RawLine×ℕ := a.charge
theorem chargedWords_eq {k:ℕ} (a:PriceCase h k) : a.chargedWords=a.charge := rfl
end PriceCase
variable (rows:Cells n) (o:Fin n) (z:SerialCell h (Fin n)) (hits:List (SerialHit h (Fin n)))
    (hr:rows.length≤n^2) (hz:z∈(storedSerial h (List.finRange n)).1) (G:SimpleGraph (Fin n))
    (g:Represents (edgeVal (rowEdge rows)) G) (hg:G.Connected) (hn:2≤n)
    (F:hits=rowExpected (edgeVal (rowEdge rows)) (List.finRange n) o z)
    (r:z.2.key.Nodes) (t:TagTable z.2.key n) (er:(Executable.rawNodes z.2.key).head?=some r)
    (et:(tagCells rows o z).1=some t) (v:Recovered rows o z t (z.2.key.pegTag r))
theorem record_charge : (recordCase rows o z hits hr hz G g hg hn F r t er et v).chargedWords=
    acceptedLP rows o z v.w t (z.2.key.pegTag r) v.tag ((n+2)^fixedNamePower h) (realCap rows o z hr hz r t er et v) hits := rfl
#print axioms record_charge
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
