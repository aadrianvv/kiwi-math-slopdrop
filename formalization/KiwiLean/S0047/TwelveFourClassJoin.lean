import KiwiLean.S0047.TwelveFourClass00
import KiwiLean.S0047.TwelveFourClass01
import KiwiLean.S0047.TwelveFourClass02
import KiwiLean.S0047.TwelveFourClass03
import KiwiLean.S0047.TwelveFourClass04
import KiwiLean.S0047.TwelveFourClass05
import KiwiLean.S0047.TwelveFourClass06
import KiwiLean.S0047.TwelveFourClass07
import KiwiLean.S0047.TwelveFourClass08
import KiwiLean.S0047.TwelveFourClass09
import KiwiLean.S0047.TwelveFourClass10
import KiwiLean.S0047.TwelveFourClass11
import KiwiLean.S0047.TwelveFourClass12
import KiwiLean.S0047.TwelveFourClass13
import KiwiLean.S0047.TwelveFourClass14
import KiwiLean.S0047.TwelveFourClass15
import KiwiLean.S0047.TwelveFourClass16
import KiwiLean.S0047.TwelveFourClass17
import KiwiLean.S0047.TwelveFourClass18
import KiwiLean.S0047.TwelveFourClass19
namespace KiwiLean.S0047.TwelveFour
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
theorem cover : quickPartitionRows 12 12 = rs00 ++ rs01 ++ rs02 ++ rs03 ++ rs04 ++ rs05 ++ rs06 ++ rs07 ++ rs08 ++ rs09 ++ rs10 ++ rs11 ++ rs12 ++ rs13 ++ rs14 ++ rs15 ++ rs16 ++ rs17 ++ rs18 ++ rs19 :=by decide
theorem num_0_false : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [4,4,4] false=(2*Nat.factorial 12:ℤ)*2:=by
  rw [ordered,cover]
  simp only [List.map_append,List.sum_append,coeff00_0_false,coeff01_0_false,coeff02_0_false,coeff03_0_false,coeff04_0_false,coeff05_0_false,coeff06_0_false,coeff07_0_false,coeff08_0_false,coeff09_0_false,coeff10_0_false,coeff11_0_false,coeff12_0_false,coeff13_0_false,coeff14_0_false,coeff15_0_false,coeff16_0_false,coeff17_0_false,coeff18_0_false,coeff19_0_false]
  norm_num [Nat.factorial]
theorem num_0_true : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [4,4,4] true=(2*Nat.factorial 12:ℤ)*9:=by
  rw [ordered,cover]
  simp only [List.map_append,List.sum_append,coeff00_0_true,coeff01_0_true,coeff02_0_true,coeff03_0_true,coeff04_0_true,coeff05_0_true,coeff06_0_true,coeff07_0_true,coeff08_0_true,coeff09_0_true,coeff10_0_true,coeff11_0_true,coeff12_0_true,coeff13_0_true,coeff14_0_true,coeff15_0_true,coeff16_0_true,coeff17_0_true,coeff18_0_true,coeff19_0_true]
  norm_num [Nat.factorial]
theorem num_1_false : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [3,3,3,3] false=(2*Nat.factorial 12:ℤ)*5:=by
  rw [ordered,cover]
  simp only [List.map_append,List.sum_append,coeff00_1_false,coeff01_1_false,coeff02_1_false,coeff03_1_false,coeff04_1_false,coeff05_1_false,coeff06_1_false,coeff07_1_false,coeff08_1_false,coeff09_1_false,coeff10_1_false,coeff11_1_false,coeff12_1_false,coeff13_1_false,coeff14_1_false,coeff15_1_false,coeff16_1_false,coeff17_1_false,coeff18_1_false,coeff19_1_false]
  norm_num [Nat.factorial]
theorem num_1_true : quickRowNumerator 12 (fastSmallChar 2) [6,4,2] [3,3,3,3] true=(2*Nat.factorial 12:ℤ)*2:=by
  rw [ordered,cover]
  simp only [List.map_append,List.sum_append,coeff00_1_true,coeff01_1_true,coeff02_1_true,coeff03_1_true,coeff04_1_true,coeff05_1_true,coeff06_1_true,coeff07_1_true,coeff08_1_true,coeff09_1_true,coeff10_1_true,coeff11_1_true,coeff12_1_true,coeff13_1_true,coeff14_1_true,coeff15_1_true,coeff16_1_true,coeff17_1_true,coeff18_1_true,coeff19_1_true]
  norm_num [Nat.factorial]
end
end KiwiLean.S0047.TwelveFour
