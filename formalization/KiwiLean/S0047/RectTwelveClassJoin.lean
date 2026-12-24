import KiwiLean.S0047.RectTwelveClass00
import KiwiLean.S0047.RectTwelveClass01
import KiwiLean.S0047.RectTwelveClass02
import KiwiLean.S0047.RectTwelveClass03
import KiwiLean.S0047.RectTwelveClass04
import KiwiLean.S0047.RectTwelveClass05
import KiwiLean.S0047.RectTwelveClass06
import KiwiLean.S0047.RectTwelveClass07
import KiwiLean.S0047.RectTwelveClass08
import KiwiLean.S0047.RectTwelveClass09
import KiwiLean.S0047.RectTwelveClass10
namespace KiwiLean.S0047.Rect12Cert
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
theorem all_classes : quickPartitionRows 12 12 = rows00 ++ rows01 ++ rows02 ++ rows03 ++ rows04 ++ rows05 ++ rows06 ++ rows07 ++ rows08 ++ rows09 ++ rows10 := by decide
theorem true_positive : quickRowNumerator 12 (fastSmallChar 2) [4,4,4] [6,6] true = 958003200 := by
  rw [ordered,all_classes]
  simp only [List.map_append,List.sum_append,sum00,sum01,sum02,sum03,sum04,sum05,sum06,sum07,sum08,sum09,sum10] 
  norm_num
#print axioms true_positive
end
end KiwiLean.S0047.Rect12Cert
