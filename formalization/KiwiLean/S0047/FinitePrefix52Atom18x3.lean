import KiwiLean.S0047.FinitePrefix52Atom18x4
import KiwiLean.S0047.FinitePieceCached
import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Prefix.FiftyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem block168000rows0sum : (block168000rows0.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (30139259222255040,87701398424228160) := by decide +kernel

private theorem block168000rows1sum : (block168000rows1.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (-2418565438111680,-26213920919334720) := by decide +kernel

private theorem block168000rows2sum : (block168000rows2.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (-5619585423868416,-15571901740082688) := by decide +kernel

private theorem block168000rows3sum : (block168000rows3.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (-2663298539725824,2760756895024128) := by decide +kernel

private theorem block168000rows4sum : (block168000rows4.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (-5530431381995520,-7274316029460480) := by decide +kernel

private theorem block168000rows5sum : (block168000rows5.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (-1274546617344000,-2617266658406400) := by decide +kernel

private theorem block168000rows6sum : (block168000rows6.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (171915590246400,-370507737600000) := by decide +kernel

private theorem block168000rows7sum : (block168000rows7.map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (0,0) := by decide +kernel

private theorem atom7_6_3_2y10_8sum : ((quickPartitionRows 18 18).map (cachedPair 18 block168000X [2,2,2,2,2,2,2,2,1,1])).sum =
    (12804747411456000,38414242234368000) := by
  rw [block168000classes]
  simp only [List.map_append,List.sum_append,
    block168000rows0sum,
    block168000rows1sum,
    block168000rows2sum,
    block168000rows3sum,
    block168000rows4sum,
    block168000rows5sum,
    block168000rows6sum,
    block168000rows7sum]
  decide +kernel

theorem atom7_6_3_2y10_8 : Both (rowsShape [7,6,3,2]) (columnShape [10,8]) := by
  refine dual (n:=18) [7,6,3,2] [10,8] [2,2,2,2,2,2,2,2,1,1] (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_
  exact cached_suffices block168000valid (by decide) atom7_6_3_2y10_8sum (by decide) (by decide)

#print axioms atom7_6_3_2y10_8
end
end KiwiLean.S0047.FiniteCore.Prefix.FiftyTwo
