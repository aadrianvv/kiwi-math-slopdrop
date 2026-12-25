import KiwiLean.S0047.EnlargedDepthFourNumerics
namespace KiwiLean.S0047.ShortTail
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth_four_check12b (r:ℕ) (lo:6≤r) (hi:r≤10) : depthFourCheck 12 r=true := by
  interval_cases r <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth_four_check12c (r:ℕ) (lo:11≤r) (hi:r≤15) : depthFourCheck 12 r=true := by
  interval_cases r <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depth_four_check12d (r:ℕ) (lo:16≤r) (hi:r≤20) : depthFourCheck 12 r=true := by
  interval_cases r <;> decide +kernel

theorem depth_four_check (m r:ℕ) (hm:m=10∨m=12) (lo:0<r) (hi:2*r<3*m+6) : depthFourCheck m r=true := by
  rcases hm with rfl|rfl
  · exact depth_four_check10 r lo (by omega)
  · by_cases a:r≤5
    · exact depth_four_check12a r lo a
    · by_cases b:r≤10
      · exact depth_four_check12b r (by omega) b
      · by_cases c:r≤15
        · exact depth_four_check12c r (by omega) c
        · exact depth_four_check12d r (by omega) (by omega)
#print axioms depth_four_check
end KiwiLean.S0047.ShortTail
