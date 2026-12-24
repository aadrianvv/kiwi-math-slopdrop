import KiwiLean.R404.Dec24PhysicalRestrictionGraph
import KiwiLean.R404.Dec24EmbeddedHardGuard
/-! Raw physical matching: both recorded crossings come from the same
colored set, without a metric or a continuum-law assumption. -/
noncomputable section
namespace KiwiLean.R404.GPSBoundary
open Set TopologicalSpace Topology GPSHereditary GPSQuad
variable {E X:Type*} [TopologicalSpace E] [TopologicalSpace X]
def sideMatched (R : E→E→Prop) (rep : E → EmbeddedTest X) : Set (State R × CanonicalState X) :=
  {z | ∃ V : Set X, (∀ F, F ∈ z.1.crossed ↔ embeddedCrossed V (rep F)) ∧ (∀ q, q ∈ z.2.crossed ↔ crossed V q)}

end KiwiLean.R404.GPSBoundary
