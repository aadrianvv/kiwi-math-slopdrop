import KiwiLean.R412.ClockMemoryBits
import KiwiLean.R412.SearchTapeGrowthFace
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem g_radixBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>Kit.radixBits (v0 a) (v1 a)) :=by
  exact (Growth.mul (Growth.const 16384) (Growth.add (Growth.add h0 h1) (Growth.const 1)))

theorem g_denomBits {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>Kit.denomBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  exact (Growth.mul (g_radixBits h1 h4) (Growth.add h3 (Growth.add (Growth.add h2 (Growth.const 1)) (Growth.add (Growth.mul (Growth.add h2 (Growth.const 1)) (Growth.mul h0 h0)) (Growth.const 1)))))

theorem g_reachBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>reachBits (v0 a) (v1 a)) :=by
  exact (Growth.add h0 (Growth.add (Growth.add h0 (Growth.const 1)) (Growth.add (Growth.mul (Growth.const 2) h1) (Growth.const 1))))

theorem g_metricBits {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>Kit.metricBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  have z_D:=(g_denomBits h0 h1 h2 h3 h5)
  exact (Growth.add (Growth.add z_D z_D) (Growth.add (Growth.add (g_reachBits (Growth.add (g_radixBits h1 h5) h0) h4) h2) (Growth.const 1)))

#print axioms g_metricBits
end KiwiLean.R412.BitWork.FeeBounds
