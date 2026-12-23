import KiwiLean.R412.SearchBits
import KiwiLean.R412.SearchTapeGrowthFace
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem g_vertexBits {f0 f1 f2:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) :
    Growth s (fun a=>vertexBits (f0 a) (f1 a) (f2 a)) :=by
  exact (Growth.mul h0 (Growth.add (Growth.add h0 h1) (Growth.mul (Growth.mul (Growth.const 2) h2) (Growth.add h0 (Growth.const 2)))))

theorem g_denominator {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>denominator (f0 a) (f1 a)) :=by
  exact (Growth.mul (Growth.mul (Growth.const 4096) h0) (Growth.pow h1 2))

theorem g_outer {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>outer (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.mul (Growth.const 2048) h0) (Growth.pow h1 2)) (Growth.const 1))

theorem g_inner {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>inner (f0 a) (f1 a)) :=by
  exact (Growth.add (Growth.mul (Growth.mul (Growth.const 16384) h0) (Growth.pow h1 2)) (Growth.const 1))

theorem g_solutionBits {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>solutionBits (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  exact (Growth.add (g_vertexBits h0 h1 h2) (Growth.mul (Growth.add (g_vertexBits h0 h1 h2) (g_denominator h0 h3)) (Growth.mul (g_outer h0 h3) (g_inner h0 h3))))

#print axioms g_solutionBits
end KiwiLean.R412.BitWork.FeeBounds
