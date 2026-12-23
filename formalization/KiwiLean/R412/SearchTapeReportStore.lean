import KiwiLean.R412.SearchTapeSignalBank
import KiwiLean.R412.SearchTapeStageMemory
/-! Literal one-page numbers handed to the paid terminal chart and verifier. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Perturbation.Exact Adaptive
variable {X E:Type} {M m:ℕ}
structure ReportStore (X E:Type) where
  distances:List ((X×X)×Fraction)
  signal:SignalPage X E

def ReportStore.distance (p:ReportStore X E) (eq:X→X→Bool×ℕ):=pageRead eq p.distances

structure ReportStore.Reads (p:ReportStore X E) (eq:X→X→Bool×ℕ) (edge:E→E→Bool×ℕ)
    (s:Report X E M m):Prop where
  dist:∀x y,CertifiedTape (p.distance eq x y).1 ∧ (p.distance eq x y).1.read=s.d x y
  signal:p.signal.Reads edge eq s.S

end KiwiLean.R412.BitWork
