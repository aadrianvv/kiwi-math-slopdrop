import KiwiLean.S0047.FiniteTenTable
import KiwiLean.S0047.PackedEnumeration
namespace KiwiLean.S0047
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
theorem layerTen_0 : mnLayerOK tenChar 0 = true := by rw [← quickMNLayer_eq]; decide
theorem layerTen_1 : mnLayerOK tenChar 1 = true := by rw [← quickMNLayer_eq]; decide
theorem layerTen_2 : mnLayerOK tenChar 2 = true := by rw [← quickMNLayer_eq]; decide
theorem layerTen_3 : mnLayerOK tenChar 3 = true := by rw [← quickMNLayer_eq]; decide
theorem layerTen_4 : mnLayerOK tenChar 4 = true := by rw [← quickMNLayer_eq]; decide
theorem layerTen_5 : mnLayerOK tenChar 5 = true := by rw [← quickMNLayer_eq]; decide
#print axioms layerTen_5
end KiwiLean.S0047
