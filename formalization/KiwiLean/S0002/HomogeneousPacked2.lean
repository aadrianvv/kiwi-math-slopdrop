import KiwiLean.S0002.HomogeneousPacked
import KiwiLean.S0002.HomogeneousTable2

namespace KiwiLean.S0002.HomogeneousPacked2
open DensePolyCertificate DensePolyInteger DensePolyBounds HomogeneousInput HomogeneousPacked HomogeneousTable

-- Individual kernel arithmetic check, not a compiler-only evaluation.
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 100000 in
set_option maxRecDepth 8192 in
theorem exact_table : ∀ x y : ℝ, evalPoly x y cert2=evalPoly x y table2 := by
  apply packed_accumulate_real (B:=2^280) (K:=64) (by decide) (rNumerator X2 Y2 Z2) (tNumerator X2 Y2 Z2) table2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 5000000 in
theorem table_nonneg : polyNonneg table2=true := by decide +kernel

theorem cert_eval_nonneg {x y : ℝ} (hx : 0≤x) (hy : 0≤y) : 0≤evalPoly x y cert2 := by
  rw [exact_table]
  exact evalPoly_nonneg hx hy table_nonneg

end KiwiLean.S0002.HomogeneousPacked2
