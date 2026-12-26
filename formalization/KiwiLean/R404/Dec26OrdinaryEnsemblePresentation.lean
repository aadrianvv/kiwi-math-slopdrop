
import KiwiLean.R404.Dec26OrdinaryLoopObservation
import KiwiLean.R404.Dec26OrdinaryLoopHitLaw
import KiwiLean.R404.Dec26OrdinaryPhysicalOrientedLoops

/-! A concrete CCK loop-space presentation only needs to describe its
metric and its geometric encodings. Borel measurability on Bernoulli
bits, metric invariance and the exact samplewise red/blue involution all
follow; none of those three is a probabilistic input. The microscopic
field is the Hausdorff closure of the actual finite oriented hex cycles.
The curve code may quotient positive changes of parameter, including a
choice of phase. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory Metric unitInterval KiwiLean.R404.OrdinaryLoopMetric
open KiwiLean.R398 (flipColors)
open scoped unitInterval ENNReal
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

structure Presentation (R : ℕ → ℝ) (compactify : (ℝ × ℝ) → X) (microscopic : ℕ → Config → E)
    (J : E → E) where
  code : Curve I X → Z
  reverse : Z ≃ᵢ Z
  reversal : ∀ c, code (turnCurve clockFlip c) = reverse (code c)
  repr : E → Set Z
  distance : ∀ u v, edist u v = hausdorffEDist (repr u) (repr v)
  geometry : ∀ n w, repr (microscopic n w) = closure (code '' allLoops (sourceDraw (R n) compactify) w)
  action : ∀ u, repr (J u) = reverse '' repr u

variable {R : ℕ → ℝ} {compactify : (ℝ × ℝ) → X} {microscopic : ℕ → Config → E} {J : E → E}

theorem Presentation.measurable (P : Presentation (Z:=Z) R compactify microscopic J) (n : ℕ) :
    Measurable (microscopic n) := by
  let e (i : LoopIndex) := P.code (meshCurve (sourceDraw (R n) compactify) i)
  apply OrdinaryLoopGauge.borel_ensemble e allowed allowed_measurable (microscopic n) P.repr
  intro w y
  rw [P.distance,P.geometry,hausdorffEDist_closure_left,allLoops_eq_selected,image_image]
  rfl

omit [SecondCountableTopology Z] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem Presentation.isometry (P : Presentation (Z:=Z) R compactify microscopic J) : Isometry J := by
  intro a b
  rw [P.distance,P.action,P.action,hausdorffEDist_image P.reverse.isometry,← P.distance]

omit [SecondCountableTopology Z] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem Presentation.flip (P : Presentation (Z:=Z) R compactify microscopic J) (n : ℕ) (w : Config) :
    microscopic n (flipColors w) = J (microscopic n w) := by
  have square (S : Family I X) : P.code '' turnFamily clockFlip S = P.reverse '' (P.code '' S) := by
    simp only [turnFamily,image_image]
    congr 1
    funext c
    exact P.reversal c
  have cl (A : Set Z) : (P.reverse '' closure A) = closure (P.reverse '' A) :=
    P.reverse.toHomeomorph.image_closure A
  apply eq_of_edist_eq_zero
  rw [P.distance,P.action,P.geometry,P.geometry,literal_curve_family,square,cl,hausdorffEDist_self]

#print axioms Presentation.measurable
#print axioms Presentation.isometry
#print axioms Presentation.flip
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end


