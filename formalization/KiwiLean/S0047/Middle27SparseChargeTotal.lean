import KiwiLean.S0047.Middle27SparseCharges00
import KiwiLean.S0047.Middle27SparseCharges01
import KiwiLean.S0047.Middle27SparseCharges02
import KiwiLean.S0047.Middle27SparseCharges03
import KiwiLean.S0047.Middle27SparseCharges04
import KiwiLean.S0047.Middle27SparseCharges05
import KiwiLean.S0047.Middle27SparseCharges06
import KiwiLean.S0047.Middle27SparseCharges07
import KiwiLean.S0047.Middle27SparseCharges08
import KiwiLean.S0047.Middle27SparseCharges09
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem all_charges : fibres.all proofTest = true := by
  simp only [fibres,List.all_append,charges_0, charges_1, charges_2, charges_3, charges_4, charges_5, charges_6, charges_7, charges_8, charges_9, Bool.and_true]
theorem charge_total : (fibres.map priceTerm).sum = 9792669058287848556542080211520 := by decide +kernel
theorem tags_distinct : tags.Nodup := by decide +kernel
theorem tags_cover : selected.all (fun r => decide (readKey r ∈ tags)) = true := by decide +kernel
#print axioms charge_total
end KiwiLean.S0047.Middle27Sparse
