import KiwiLean.R398.CardyChartPower

/-!
# Finite data for the mid-edge observable

In addition to the norm, side, crossing, and finite circulation
identities we ask for two bounds by probabilities of actual
monochromatic paths. No decay exponent or scaling limit is assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site}

def BoxComparison (V : Set Site) (F : ℂ → ℂ) : Prop :=
  ∀ l d : ℝ, 2 ≤ l → 4096*l ≤ d → ∀ w : ℂ, ball w d ⊆ tileRegion V →
    ∀ u v : ℂ, InteriorMid V u → InteriorMid V v → dist u w ≤ l → dist v w ≤ l →
      ∃ (c : Site) (a b : ℕ), 20 ≤ a ∧ a ≤ b ∧ (a:ℝ)/(b:ℝ) ≤ 4096*(l/d) ∧
        ‖F u-F v‖ ≤ 2*(siteLaw critical).real (BoxArm c a b ∪ BoxArmBlack c a b)

def ChartComparison (D : Pointed V) (z : Triple) (F : ℂ → ℂ) : Prop :=
  ∀ h : ℝ, radius V ^ (-Crosscut.exponent) ≤ h → h ≤ 1/100 →
    ∀ (u : ℂ), InteriorMid V u → ∀ (i : ℕ) (t : ℝ), Mid D t → OpenArc z i t →
      dist (D.relative u) (direction t) ≤ h →
        ‖F u-F (D.edge t)‖ ≤ 2*(siteLaw critical).real (chartArm D t h)

structure FiniteData (D : Pointed V) (dom : Domain V) (z : Triple) (F : ℂ → ℂ) : Prop where
  norm : ∀ u, InteriorMid V u → ‖F u‖ ≤ 1
  lines : ∀ (i : ℕ) (t : ℝ), Mid D t → OpenArc z i t → ∃ r : ℝ, F (D.edge t) = side i r
  fourth : F (D.edge (z 2)) = 1 + ↑(midQuad D dom z).prob * (τ-1)
  closed : Grid.ClosedForm V F
  interior : BoxComparison V F
  boundary : ChartComparison D z F

def FiniteObservable : Prop :=
  ∃ M : ℝ, ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), M ≤ radius V →
    ∀ z : Triple, MidMarks D z → Window z → ∃ F, FiniteData D dom z F

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
