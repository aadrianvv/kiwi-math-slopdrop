import KiwiLean.R404.Dec23StripWindowCore
import KiwiLean.R404.TriangularRectPivotalUpper
import KiwiLean.R404.TriangularArmTranslation
/-! Raw physical interfaces for transporting the same Bernoulli budget,
without loading unrelated geometry while proving the scalar bootstrap. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

/-- Output with only genuinely local probabilities, on the full macroscopic
scale. The strip mesh aR may be tiny, but is uniform in p. -/
structure JointFisherGeometry (Λ b a q k U : ℝ) : Prop where
  mesh : 0<a
  strip_pos : 0<q
  strip_le_one : q≤1
  lower_pos : 0<k
  upper_pos : 0<U
  laws : ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    StripWindow p q ⌊a*R⌋₊ ∧ StripWindow (unitInterval.symm p) q ⌊a*R⌋₊ ∧
    ∀z:Site,∀L:ℕ,0<L→(L:ℝ)≤b*R→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm z L) ∧
      (siteLaw p).real (fullPlaneArm z L)≤U*(L:ℝ)^(-armExponent)

structure ShortJointBudget (Λ v δ k U V:ℝ):Prop where
  laws : ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    (∀L:ℕ,0<L→(L:ℝ)≤δ*R→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm 0 L) ∧
       (siteLaw p).real (fullPlaneArm 0 L)≤U*(L:ℝ)^(-armExponent)) ∧
    ∀t:Icc (0:ℝ) 1,|(t:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|→
      ∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (min (t:ℝ) (1/2)) (max (t:ℝ) (1/2))→RectArmPower u ⌊v*R⌋₊ V

end KiwiLean.R404.Triangular
end
