import KiwiLean.S0047.Middle27SparseCensus
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem lower_paid : selected.all lowerOK = true := by decide +kernel
#print axioms lower_paid
end KiwiLean.S0047.Middle27Sparse
