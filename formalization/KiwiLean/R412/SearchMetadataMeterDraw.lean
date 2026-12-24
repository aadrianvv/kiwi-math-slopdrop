import KiwiLean.R412.SearchMetadataSlotRank
import KiwiLean.R412.SearchTerminalNoise
/-! An actual slot draw owns the price of reading the ordinal name in
the two pre-wall tests (base and cap), and once for each fence query
in the real terminalWallScan. Thus the original chart interpreter can
retain its pure index argument without granting free name lookups. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Perturbation
variable {X E:Type} [DecidableEq X] [DecidableEq E] {l M:ℕ}
  (xs:FinBook X) (es:FinBook E) (sb:FinBook (Slots X E l M))
def slotMeterDraw (k:ℕ) (draw:sb.Id→Word×ℕ) (j:sb.Id):Word×ℕ :=
  let v:=slotOut xs es sb k j;let d:=draw j;(d.1,d.2+(xs.data.length+2)*v.2+3)
theorem slotMeterDraw_read (k:ℕ) (draw:sb.Id→Word×ℕ) (j:sb.Id):
    (slotMeterDraw xs es sb k draw j).1=(draw j).1 := rfl
def slotMapTime (s e x k:ℕ):=((3*s+2)*(k+1)+k+3)+(1+e*(k+4)+3)+(1+x*(k+4)+3)+3*k+6
theorem slotMeterDraw_fee (k:ℕ) (draw:sb.Id→Word×ℕ) (j:sb.Id) (C:ℕ) (H:(draw j).2≤C):
    (slotMeterDraw xs es sb k draw j).2≤C+(xs.data.length+2)*slotMapTime sb.data.length es.data.length xs.data.length k+3 := by
  have E:=(slotIndex_fees xs es sb k j (slotIndex xs es sb j)).1
  exact Nat.add_le_add_right (Nat.add_le_add H (Nat.mul_le_mul_left _ E)) 3
/-- The extra draw charge covers *each* concrete visit in the wall list
and both non-wall references to the same numerical slot. -/
theorem slotMeterDraw_pays (k:ℕ) (draw:sb.Id→Word×ℕ) (j:sb.Id):
    (draw j).2+(xs.data.map fun _=>(slotOut xs es sb k j).2).sum+
      (slotOut xs es sb k j).2+(slotOut xs es sb k j).2≤(slotMeterDraw xs es sb k draw j).2 := by
  simp only [slotMeterDraw,List.map_const',List.sum_replicate,nsmul_eq_mul]
  let c:=(slotOut xs es sb k j).2
  change (draw j).2+xs.data.length*c+c+c≤(draw j).2+(xs.data.length+2)*c+3
  rw [Nat.add_mul]
  omega
#print axioms slotMeterDraw_fee
#print axioms slotMeterDraw_pays
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
