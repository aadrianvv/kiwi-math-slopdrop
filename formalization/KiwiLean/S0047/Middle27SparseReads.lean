import KiwiLean.S0047.Middle27SparseTest00
import KiwiLean.S0047.Middle27SparseRun01
import KiwiLean.S0047.Middle27SparseRun04
import KiwiLean.S0047.Middle27SparseRun07
import KiwiLean.S0047.Middle27SparseRun10
import KiwiLean.S0047.Middle27SparseRun13
import KiwiLean.S0047.Middle27SparseRun16
import KiwiLean.S0047.Middle27SparseRun19
import KiwiLean.S0047.Middle27SparseRun22
import KiwiLean.S0047.Middle27SparseRun25
import KiwiLean.S0047.Middle27SparseRun28
import KiwiLean.S0047.Middle27SparseRun31
import KiwiLean.S0047.Middle27SparseRun34
import KiwiLean.S0047.Middle27SparseRun37
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem all_true_reads : selected.all trueRead = true := by
  simp only [selected,List.all_append,block_ok_0, block_ok_1, block_ok_2, block_ok_3, block_ok_4, block_ok_5, block_ok_6, block_ok_7, block_ok_8, block_ok_9, block_ok_10, block_ok_11, block_ok_12, block_ok_13, block_ok_14, block_ok_15, block_ok_16, block_ok_17, block_ok_18, block_ok_19, block_ok_20, block_ok_21, block_ok_22, block_ok_23, block_ok_24, block_ok_25, block_ok_26, block_ok_27, block_ok_28, block_ok_29, block_ok_30, block_ok_31, block_ok_32, block_ok_33, block_ok_34, block_ok_35, block_ok_36, block_ok_37, block_ok_38, block_ok_39, Bool.and_true]
#print axioms all_true_reads
end KiwiLean.S0047.Middle27Sparse
