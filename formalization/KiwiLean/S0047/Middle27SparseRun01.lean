import KiwiLean.S0047.Middle27SparseData
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem block_ok_1 : (block1).all trueRead = true := by decide +kernel
#print axioms block_ok_1
theorem block_ok_2 : (block2).all trueRead = true := by decide +kernel
#print axioms block_ok_2
theorem block_ok_3 : (block3).all trueRead = true := by decide +kernel
#print axioms block_ok_3
end KiwiLean.S0047.Middle27Sparse
