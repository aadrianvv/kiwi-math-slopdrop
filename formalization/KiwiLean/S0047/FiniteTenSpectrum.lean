import KiwiLean.S0047.FiniteTenKernel6x0
import KiwiLean.S0047.FiniteTenKernel6x7
import KiwiLean.S0047.FiniteTenKernel7x0
import KiwiLean.S0047.FiniteTenKernel7x7
import KiwiLean.S0047.FiniteTenKernel7x14
import KiwiLean.S0047.FiniteTenKernel8x0
import KiwiLean.S0047.FiniteTenKernel8x7
import KiwiLean.S0047.FiniteTenKernel8x14
import KiwiLean.S0047.FiniteTenKernel8x21
import KiwiLean.S0047.FiniteTenKernel9x0
import KiwiLean.S0047.FiniteTenKernel9x7
import KiwiLean.S0047.FiniteTenKernel9x14
import KiwiLean.S0047.FiniteTenKernel9x21
import KiwiLean.S0047.FiniteTenKernel9x28
import KiwiLean.S0047.FiniteTenKernel10x0
import KiwiLean.S0047.FiniteTenKernel10x3
import KiwiLean.S0047.FiniteTenKernel10x6
import KiwiLean.S0047.FiniteTenKernel10x9
import KiwiLean.S0047.FiniteTenKernel10x12
import KiwiLean.S0047.FiniteTenKernel10x15
import KiwiLean.S0047.FiniteTenKernel10x18
import KiwiLean.S0047.FiniteTenKernel10x21
import KiwiLean.S0047.FiniteTenKernel10x24
import KiwiLean.S0047.FiniteTenKernel10x27
import KiwiLean.S0047.FiniteTenKernel10x30
import KiwiLean.S0047.FiniteTenKernel10x33
import KiwiLean.S0047.FiniteTenKernel10x36
import KiwiLean.S0047.FiniteTenKernel10x39
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
theorem tenPartitionCover_6 : quickPartitionRows 6 6 = tenKernel6x0 ++ tenKernel6x7 := by decide
theorem layerTen_6 : mnLayerOK tenChar 6 = true := by
  rw [← quickMNLayer_eq, tenLayer_rows, tenPartitionCover_6]
  simp only [List.all_append,tenKernel6x0_mn,tenKernel6x7_mn, Bool.and_true]
theorem tenPartitionCover_7 : quickPartitionRows 7 7 = tenKernel7x0 ++ tenKernel7x7 ++ tenKernel7x14 := by decide
theorem layerTen_7 : mnLayerOK tenChar 7 = true := by
  rw [← quickMNLayer_eq, tenLayer_rows, tenPartitionCover_7]
  simp only [List.all_append,tenKernel7x0_mn,tenKernel7x7_mn,tenKernel7x14_mn, Bool.and_true]
theorem tenPartitionCover_8 : quickPartitionRows 8 8 = tenKernel8x0 ++ tenKernel8x7 ++ tenKernel8x14 ++ tenKernel8x21 := by decide
theorem layerTen_8 : mnLayerOK tenChar 8 = true := by
  rw [← quickMNLayer_eq, tenLayer_rows, tenPartitionCover_8]
  simp only [List.all_append,tenKernel8x0_mn,tenKernel8x7_mn,tenKernel8x14_mn,tenKernel8x21_mn, Bool.and_true]
theorem tenPartitionCover_9 : quickPartitionRows 9 9 = tenKernel9x0 ++ tenKernel9x7 ++ tenKernel9x14 ++ tenKernel9x21 ++ tenKernel9x28 := by decide
theorem layerTen_9 : mnLayerOK tenChar 9 = true := by
  rw [← quickMNLayer_eq, tenLayer_rows, tenPartitionCover_9]
  simp only [List.all_append,tenKernel9x0_mn,tenKernel9x7_mn,tenKernel9x14_mn,tenKernel9x21_mn,tenKernel9x28_mn, Bool.and_true]
theorem tenPartitionCover_10 : quickPartitionRows 10 10 = tenKernel10x0 ++ tenKernel10x3 ++ tenKernel10x6 ++ tenKernel10x9 ++ tenKernel10x12 ++ tenKernel10x15 ++ tenKernel10x18 ++ tenKernel10x21 ++ tenKernel10x24 ++ tenKernel10x27 ++ tenKernel10x30 ++ tenKernel10x33 ++ tenKernel10x36 ++ tenKernel10x39 := by decide
theorem layerTen_10 : mnLayerOK tenChar 10 = true := by
  rw [← quickMNLayer_eq, tenLayer_rows, tenPartitionCover_10]
  simp only [List.all_append,tenKernel10x0_mn,tenKernel10x3_mn,tenKernel10x6_mn,tenKernel10x9_mn,tenKernel10x12_mn,tenKernel10x15_mn,tenKernel10x18_mn,tenKernel10x21_mn,tenKernel10x24_mn,tenKernel10x27_mn,tenKernel10x30_mn,tenKernel10x33_mn,tenKernel10x36_mn,tenKernel10x39_mn, Bool.and_true]
theorem tenChar_eq_mnRows {u c : List ℕ} (h : c.sum ≤ 10)
    (hc : c ∈ partitionRows c.sum c.sum) (hu : u ∈ partitionRows c.sum c.sum) :
    tenChar u c = mnRows u c := by
  apply certified_mnRows (N := 10) tenChar _ _ _ h hc hu
  intro n hn
  interval_cases n
  · exact layerTen_0
  · exact layerTen_1
  · exact layerTen_2
  · exact layerTen_3
  · exact layerTen_4
  · exact layerTen_5
  · exact layerTen_6
  · exact layerTen_7
  · exact layerTen_8
  · exact layerTen_9
  · exact layerTen_10

theorem signed_row_spectrum_ten {t : List ℕ} (ht : t ∈ partitionRows 10 10) :
    0 < rowNumerator 10 tenChar [4,3,2,1] t true ∧
    if t ∈ exteriorExceptionsTen then rowNumerator 10 tenChar [4,3,2,1] t false = 0
    else 0 < rowNumerator 10 tenChar [4,3,2,1] t false := by
  have hall : (quickPartitionRows 10 10).all tenSectorCheck = true := by
    rw [tenPartitionCover_10]
    simp only [List.all_append,tenKernel10x0_sectors,tenKernel10x3_sectors,tenKernel10x6_sectors,tenKernel10x9_sectors,tenKernel10x12_sectors,tenKernel10x15_sectors,tenKernel10x18_sectors,tenKernel10x21_sectors,tenKernel10x24_sectors,tenKernel10x27_sectors,tenKernel10x30_sectors,tenKernel10x33_sectors,tenKernel10x36_sectors,tenKernel10x39_sectors, Bool.and_true]
  have hh := List.all_eq_true.mp hall t (by rwa [quickPartitionRows_eq])
  simpa only [tenSectorCheck,decide_eq_true_eq,quickRowNumerator_eq] using hh
#print axioms tenChar_eq_mnRows
#print axioms signed_row_spectrum_ten
end KiwiLean.S0047
