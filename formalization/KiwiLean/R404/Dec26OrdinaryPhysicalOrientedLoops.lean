import KiwiLean.R404.Dec26OrdinaryOrientedLoops
import KiwiLean.R404.Dec26OrdinaryInterfaceOrientation

/-! Actual scaled perimeter edges, followed by any compactification map,
give literal color reversal of the oriented finite-loop ensemble. No
replacing oriented curves by their unoriented traces. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set unitInterval KiwiLean.R404.OrdinaryLoopMetric
open KiwiLean.R398 (flipColors)
open scoped unitInterval
variable {X : Type*}

def interp (u v : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*u.1+t*v.1,(1-t)*u.2+t*v.2)
def sourceDraw (R : ℝ) (embed : (ℝ × ℝ) → X) (e : Step) (t : ℝ) : X :=
  embed (let z := interp (cart (triCoords (first e))) (cart (triCoords (last e))) t
         (z.1/R,z.2/R))

theorem sourceDraw_flip (R : ℝ) (embed : (ℝ × ℝ) → X) (e : Step) (t : ℝ) :
    sourceDraw R embed (reverse e) t = sourceDraw R embed e (1-t) := by
  have sq : ∀ u v : ℝ × ℝ, interp v u t = interp u v (1-t) := by
    intro u v
    unfold interp
    congr 1 <;> ring
  simp only [sourceDraw,last_reverse,first_reverse,sq]

theorem literal_curve_family (R : ℝ) (compactify : (ℝ × ℝ) → X) (w : Config) :
    allLoops (sourceDraw R compactify) (flipColors w) =
      turnFamily clockFlip (allLoops (sourceDraw R compactify) w) :=
  oriented_ensemble_flip _ (sourceDraw_flip R compactify) w

#print axioms literal_curve_family
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end
