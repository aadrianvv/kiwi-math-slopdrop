import KiwiLean.R412.ClockMemoryBits
import KiwiLean.R412.SearchTapeGrowthFace
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem g_radixBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>Kit.radixBits (v0 a) (v1 a)) :=by
  dsimp only [Kit.radixBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_denomBits {v0 v1 v2 v3 v4:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) :
    Growth s (fun a=>Kit.denomBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a)) :=by
  dsimp only [Kit.denomBits]
  repeat' first | assumption | apply g_radixBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_reachBits {v0 v1:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) :
    Growth s (fun a=>reachBits (v0 a) (v1 a)) :=by
  dsimp only [reachBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_metricBits {v0 v1 v2 v3 v4 v5:α→ℕ} (h0:Growth s v0) (h1:Growth s v1) (h2:Growth s v2) (h3:Growth s v3) (h4:Growth s v4) (h5:Growth s v5) :
    Growth s (fun a=>Kit.metricBits (v0 a) (v1 a) (v2 a) (v3 a) (v4 a) (v5 a)) :=by
  dsimp only [Kit.metricBits]
  repeat' first | assumption | apply g_denomBits | apply g_reachBits | apply g_radixBits | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_metricBits
end KiwiLean.R412.BitWork.FeeBounds
