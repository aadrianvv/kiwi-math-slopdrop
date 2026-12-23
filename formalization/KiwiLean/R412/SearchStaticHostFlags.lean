import KiwiLean.R412.SearchStaticWords
import KiwiLean.R412.SearchForestIndexedRead
import KiwiLean.R412.SearchRawDeck
/-! Read the actual fixed-host manifest by the stored finite shape ordinal.
No test of geometric success or of shape isomorphism is taken as input. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {V E X:Type} {h:ℕ} [Fintype X]
def hasCellFlag (b:Shape h) : Bool := @decide (Nonempty b.Cells) (Classical.propDecidable _)
def hostFlags (H:Diagram V E) (b:Shape h) := ((placementBook H b).isSome,hasCellFlag b)
def hostTable (H:Diagram V E) (h:ℕ) : List (Bool×Bool) :=
  (Executable.stock h).shape.map (hostFlags H)
def hostAt (H:Diagram V E) (z:SerialCell h X) := ordinalRead (hostTable H h) z.2.shapeId
theorem hostAt_actual (H:Diagram V E) (xs:List X) (o:X) (z:SerialCell h X) (hz:z∈(storedSerial h xs).1) :
    (hostAt H z).1=some (hostFlags H z.2.key) := by
  obtain ⟨hk,_⟩:=rawSerial_addresses h xs o z hz
  simp only [hostAt,ordinalRead_val,hostTable,List.getElem?_map,hk,Option.map_some]
theorem hostAt_work (H:Diagram V E) (xs:List X) (o:X) (z:SerialCell h X) (hz:z∈(storedSerial h xs).1) :
    (hostAt H z).2≤3*(Executable.stock h).shape.length+2 := by
  obtain ⟨hk,_⟩:=rawSerial_addresses h xs o z hz
  obtain ⟨hb,_⟩:=List.getElem?_eq_some_iff.mp hk
  exact (ordinalRead_cost (hostTable H h) z.2.shapeId).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb.le) 2)
def firstGate (H:Diagram V E) (z:SerialCell h X) :=
  let v:=hostAt H z
  match v.1 with
  | none => (false,v.2+2)
  | some a=>(a.1 && a.2,v.2+4)
theorem firstGate_exact (H:Diagram V E) (xs:List X) (o:X) (z:SerialCell h X) (hz:z∈(storedSerial h xs).1) :
    (firstGate H z).1=true ↔ (∃p,placementBook H z.2.key=some p) ∧ Nonempty z.2.key.Cells := by
  simp only [firstGate,hostAt_actual H xs o z hz,hostFlags,hasCellFlag,Bool.and_eq_true,decide_eq_true_iff,Option.isSome_iff_exists]
#print axioms firstGate_exact
#print axioms hostAt_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
