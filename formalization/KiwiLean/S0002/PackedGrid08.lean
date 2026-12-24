import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_24 : Numerical.differenceN 24 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_25 : Numerical.differenceN 25 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_26 : Numerical.differenceN 26 ((2:ℤ)^365)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
