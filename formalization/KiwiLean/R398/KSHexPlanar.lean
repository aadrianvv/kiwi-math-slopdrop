import KiwiLean.R398.KSHexRoadSwitch
import KiwiLean.R398.CardyFromFinite

/-!
# Reduction to three finite planar identities

Every midpoint value is the actual finite partner observable.
No modulus, separation probability, contour integral, or convergence
rate remains in the hypotheses. The geometric inputs concern cyclic
ordering through a single deleted star and the exact boundary values.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

open KS.Hex

def ThroughOrder : Prop :=
  ∀ {V : Set Site} [Finite V], Domain V → ∀ {D : Pointed V} {z : Triple} {A : Anchors V},
    A.Positioned D z → Wide z → A.PlanarThrough

def BoundaryPairs : Prop :=
  ∀ {V : Set Site} [Finite V], Domain V → ∀ {D : Pointed V} {z : Triple} {A : Anchors V},
    A.Positioned D z → Wide z →
      ∀ i t, Mid D t → OpenArc z i t → ∃ r : ℝ, A.F (D.edge t) = side i r

def FourthPair : Prop :=
  ∀ {V : Set Site} [Finite V] (dom : Domain V) {D : Pointed V} {z : Triple} {A : Anchors V},
    A.Positioned D z → Wide z → Mid D (z 2) →
      A.F (D.edge (z 2)) = 1 + (τ-1)*↑(midQuad D dom z).prob

theorem finite_of_planar (through : ThroughOrder) (sides : BoundaryPairs) (fourth : FourthPair) :
    FiniteObservable := by
  obtain ⟨M,large⟩ := eventually_atTop.mp KS.Hex.eventually_fine
  refine ⟨M,?_⟩
  intro V dom D hi z marks window
  let : Finite V := dom.1.to_subtype
  obtain ⟨A,pos⟩ := Anchors.exists_positioned marks window.wide
  obtain ⟨fine,tiny⟩ := large (radius V) hi
  refine ⟨A.F,fun u _ => A.F_norm u,sides dom pos window.wide,?_,
    A.closedForm (through dom pos window.wide),pos.box dom,pos.chart dom window.wide fine tiny⟩
  rw [fourth dom pos window.wide (marks.2 2),mul_comm]

theorem marked_of_planar (through : ThroughOrder) (sides : BoundaryPairs) (fourth : FourthPair) :
    MarkedCardy := marked_of_finite (finite_of_planar through sides fourth)

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
