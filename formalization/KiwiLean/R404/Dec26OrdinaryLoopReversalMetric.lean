import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Basic.ENNReal.Basic

/-! Simultaneous reversal in the actual distance formula (Camia--Conijn--
Kiss, (15)). The parametrization infimum and the two directed sup-inf
distances between closed ensembles are retained, not replaced by a
single Hausdorff distance between traces. All statements allow arbitrary
classes of allowed parametrizations and empty sets, without extrema. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryLoopMetric
open Set
open scoped ENNReal
variable {T X : Type*} [PseudoEMetricSpace X]
abbrev Curve (T X : Type*) := Set (T → X)
abbrev Family (T X : Type*) := Set (Curve T X)

def parameterCost (f g : T → X) : ℝ≥0∞ := ⨆ t, edist (f t) (g t)
def curveCost (A B : Curve T X) : ℝ≥0∞ := ⨅ f ∈ A, ⨅ g ∈ B, parameterCost f g
def directedCost (P Q : Family T X) : ℝ≥0∞ := ⨆ A ∈ P, ⨅ B ∈ Q, curveCost A B
def familyCost (P Q : Family T X) : ℝ≥0∞ := directedCost P Q ⊔ directedCost Q P

def turnCurve (r : T ≃ T) (A : Curve T X) : Curve T X := (fun f => f ∘ r) '' A
def turnFamily (r : T ≃ T) (P : Family T X) : Family T X := (turnCurve r) '' P

theorem curveCost_turn (r : T ≃ T) (A B : Curve T X) :
    curveCost (turnCurve r A) (turnCurve r B) = curveCost A B := by
  have turn (f g : T → X) : parameterCost (f ∘ r) (g ∘ r) = parameterCost f g :=
    r.iSup_comp (g := fun t => edist (f t) (g t))
  simp only [curveCost,turnCurve,iInf_image,turn]

theorem familyCost_turn (r : T ≃ T) (P Q : Family T X) :
    familyCost (turnFamily r P) (turnFamily r Q) = familyCost P Q := by
  simp only [familyCost,directedCost,turnFamily,iSup_image,iInf_image,curveCost_turn]

/-- On any concrete realization with precisely the parametrized loop and
ensemble distance, reversing the raw curves is automatically an isometry.
For closed loops take r(t)=1−t (not reversal of the colour convention at
only one of the two arguments). -/
theorem metric_reversal {E : Type*} [PseudoEMetricSpace E]
    (repr : E → Family T X) (formula : ∀ a b, edist a b = familyCost (repr a) (repr b))
    (r : T ≃ T) (J : E → E) (raw : ∀ a, repr (J a) = turnFamily r (repr a)) : Isometry J := by
  intro a b
  rw [formula,raw,raw,familyCost_turn,←formula]

#print axioms familyCost_turn
#print axioms metric_reversal
end KiwiLean.R404.OrdinaryLoopMetric
end



