import KiwiLean.S0047.Middle27SparseFoot01
import KiwiLean.S0047.Middle27SparseFoot02
import KiwiLean.S0047.Middle27SparseFoot03
import KiwiLean.S0047.Middle27SparseFoot04
import KiwiLean.S0047.Middle27SparseFoot05
import KiwiLean.S0047.Middle27SparseFoot06
import KiwiLean.S0047.Middle27SparseFoot07
import KiwiLean.S0047.Middle27SparseFoot08
import KiwiLean.S0047.Middle27SparseFoot09
import KiwiLean.S0047.Middle27SparseFoot10
import KiwiLean.S0047.Middle27SparseFoot11
import KiwiLean.S0047.Middle27SparseFoot12
import KiwiLean.S0047.Middle27SparseFoot13
import KiwiLean.S0047.Middle27SparseFoot14
import KiwiLean.S0047.Middle27SparseFoot15
import KiwiLean.S0047.Middle27SparseFoot16
import KiwiLean.S0047.Middle27SparseFoot17
import KiwiLean.S0047.Middle27SparseFoot18
import KiwiLean.S0047.Middle27SparseFoot19
import KiwiLean.S0047.Middle27SparseFoot20
import KiwiLean.S0047.Middle27SparseFoot21
import KiwiLean.S0047.Middle27SparseFoot22
import KiwiLean.S0047.Middle27SparseFoot23
import KiwiLean.S0047.Middle27SparseFoot24
import KiwiLean.S0047.Middle27SparseFoot25
import KiwiLean.S0047.Middle27SparseFoot26
import KiwiLean.S0047.Middle27SparseFoot27
import KiwiLean.S0047.Middle27SparseCensus
import KiwiLean.S0047.Middle27FuelStability
namespace KiwiLean.S0047.Middle27Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem catalogue_split : Middle27Single.rowsFuel 54 27 27 = Middle27Single.range27 1 ++ Middle27Single.range27 2 ++ Middle27Single.range27 3 ++ Middle27Single.range27 4 ++ Middle27Single.range27 5 ++ Middle27Single.range27 6 ++ Middle27Single.range27 7 ++ Middle27Single.range27 8 ++ Middle27Single.range27 9 ++ Middle27Single.range27 10 ++ Middle27Single.range27 11 ++ Middle27Single.range27 12 ++ Middle27Single.range27 13 ++ Middle27Single.range27 14 ++ Middle27Single.range27 15 ++ Middle27Single.range27 16 ++ Middle27Single.range27 17 ++ Middle27Single.range27 18 ++ Middle27Single.range27 19 ++ Middle27Single.range27 20 ++ Middle27Single.range27 21 ++ Middle27Single.range27 22 ++ Middle27Single.range27 23 ++ Middle27Single.range27 24 ++ Middle27Single.range27 25 ++ Middle27Single.range27 26 ++ Middle27Single.range27 27 := Middle27Single.full_split
theorem selected_split : selected=part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6 ++ part7 ++ part8 ++ part9 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18 ++ part19 ++ part20 ++ part21 ++ part22 ++ part23 ++ part24 ++ part25 ++ part26 ++ part27 := by decide +kernel
theorem selected_exact : (Middle27Single.rowsFuel 54 27 27).filter want=selected := by
  rw [catalogue_split,selected_split]
  simp only [List.filter_append,filter_1, filter_2, filter_3, filter_4, filter_5, filter_6, filter_7, filter_8, filter_9, filter_10, filter_11, filter_12, filter_13, filter_14, filter_15, filter_16, filter_17, filter_18, filter_19, filter_20, filter_21, filter_22, filter_23, filter_24, filter_25, filter_26, filter_27]
#print axioms selected_exact
end KiwiLean.S0047.Middle27Sparse
