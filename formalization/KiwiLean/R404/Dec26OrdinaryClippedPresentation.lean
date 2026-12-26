
import KiwiLean.R404.Dec26OrdinaryLoopObservation
import KiwiLean.R404.Dec26OrdinaryLoopHitLaw
import KiwiLean.R404.Dec26OrdinaryPhysicalOrientedLoops

/-! Work with the actual CCK loop distance below one. This retains exactly
the Hausdorff uniformity and all laws, while allowing the empty ensemble
on a monochromatic field. No forced extra loop or exceptional configuration
has to be discarded. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory Metric unitInterval KiwiLean.R404.OrdinaryLoopMetric
open KiwiLean.R398 (flipColors)
open scoped unitInterval ENNReal
variable {X Z E : Type*} [MetricSpace Z] [SecondCountableTopology Z]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

structure ClippedPresentation (R : ℕ → ℝ) (compactify : (ℝ × ℝ) → X) (microscopic : ℕ → Config → E)
    (J : E → E) where
  code : Curve I X → Z
  reverse : Z ≃ᵢ Z
  reversal : ∀ c, code (turnCurve clockFlip c) = reverse (code c)
  repr : E → Set Z
  distance : ∀ u v, edist u v = min (hausdorffEDist (repr u) (repr v)) 1
  geometry : ∀ n w, repr (microscopic n w) = closure (code '' allLoops (sourceDraw (R n) compactify) w)
  action : ∀ u, repr (J u) = reverse '' repr u

variable {R : ℕ → ℝ} {compactify : (ℝ × ℝ) → X} {microscopic : ℕ → Config → E} {J : E → E}

theorem ClippedPresentation.measurable (P : ClippedPresentation (Z:=Z) R compactify microscopic J) (n : ℕ) :
    Measurable (microscopic n) := by
  let e (i : LoopIndex) := P.code (meshCurve (sourceDraw (R n) compactify) i)
  apply OrdinaryLoopGauge.measurable_from_dist
  intro y
  have eq (w : Config) : edist (microscopic n w) y =
      min (hausdorffEDist (OrdinaryLoopGauge.chosen e allowed w) (P.repr y)) 1 := by
    rw [P.distance,P.geometry,hausdorffEDist_closure_left,allLoops_eq_selected,image_image]
    rfl
  simp only [eq]
  exact (OrdinaryLoopGauge.gauge e allowed allowed_measurable (P.repr y)).min measurable_const

omit [SecondCountableTopology Z] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem ClippedPresentation.isometry (P : ClippedPresentation (Z:=Z) R compactify microscopic J) : Isometry J := by
  intro a b
  rw [P.distance,P.action,P.action,hausdorffEDist_image P.reverse.isometry,← P.distance]

omit [SecondCountableTopology Z] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem ClippedPresentation.flip (P : ClippedPresentation (Z:=Z) R compactify microscopic J) (n : ℕ) (w : Config) :
    microscopic n (flipColors w) = J (microscopic n w) := by
  have square (S : Family I X) : P.code '' turnFamily clockFlip S = P.reverse '' (P.code '' S) := by
    simp only [turnFamily,image_image]
    congr 1
    funext c
    exact P.reversal c
  have cl (A : Set Z) : (P.reverse '' closure A) = closure (P.reverse '' A) :=
    P.reverse.toHomeomorph.image_closure A
  apply eq_of_edist_eq_zero
  rw [P.distance,P.action,P.geometry,P.geometry,literal_curve_family,square,cl,hausdorffEDist_self,zero_min]

#print axioms ClippedPresentation.measurable
#print axioms ClippedPresentation.isometry
#print axioms ClippedPresentation.flip
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end


