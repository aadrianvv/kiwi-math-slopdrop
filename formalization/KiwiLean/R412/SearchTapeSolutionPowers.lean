import KiwiLean.R412.SearchBits
import KiwiLean.R412.SearchTapeGrowthFace
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace KiwiLean.R412.BitWork.FeeBounds
open Adaptive Adaptive.ExactLP Bump.Exact
variable {α:Type} {s:α→ℕ}
theorem g_vertexBits {f0 f1 f2:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) :
    Growth s (fun a=>vertexBits (f0 a) (f1 a) (f2 a)) :=by
  dsimp only [vertexBits]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_denominator {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>denominator (f0 a) (f1 a)) :=by
  dsimp only [denominator]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_outer {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>outer (f0 a) (f1 a)) :=by
  dsimp only [outer]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_inner {f0 f1:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) :
    Growth s (fun a=>inner (f0 a) (f1 a)) :=by
  dsimp only [inner]
  repeat' first | assumption | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

theorem g_solutionBits {f0 f1 f2 f3:α→ℕ} (h0:Growth s f0) (h1:Growth s f1) (h2:Growth s f2) (h3:Growth s f3) :
    Growth s (fun a=>solutionBits (f0 a) (f1 a) (f2 a) (f3 a)) :=by
  dsimp only [solutionBits]
  repeat' first | assumption | apply g_vertexBits | apply g_denominator | apply g_outer | apply g_inner | apply Growth.const | apply maximum | apply decrease | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms g_solutionBits
end KiwiLean.R412.BitWork.FeeBounds
