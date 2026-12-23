import KiwiLean.R404.Dec23SignedMomentTransfer
import KiwiLean.R404.Dec23BiasMeshProbability
/-! Ordinary unconstrained microscopic correlation on a fixed genuine signed lattice path. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Function
open scoped Topology
def SignedReferenceCorrelations (lam:ℝ):Prop:=
  ∀{m:ℕ},0<m→∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→∃v:ℝ,
     Tendsto (fun r:ℝ=>sampledTagMass (nearCriticalProbability lam r) r y) atTop (𝓝 v)
end KiwiLean.R404.Triangular.RecordCross
