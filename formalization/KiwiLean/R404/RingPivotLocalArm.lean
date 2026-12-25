import KiwiLean.R404.RingPivotSiteRegion
import KiwiLean.R404.RingLocalClockCrop
import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
/-! On the SAME coloring and at the SAME center, every GPS face important to
the fixed outer circle is a true finite, centered four-arm site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalTest
open Set KiwiLean.R398.Arm GPSLocal
theorem important_forces_root {R:ℝ} {t:ℕ} (tp:1≤t) (small:2*(t:ℝ)<R/2-1)
    {z:Site} (hz:euclideanRadius z<R/2) {w:Config} (hw:w∈important z R):physicalArms z t w :=
  Clock.true_threads_crop (w:=shiftConfig z w) tp (by linarith only [small,hz] : 2*(t:ℝ)<R-euclideanRadius z-1)
    (fun _ h=>far_of_rim h) hw
#print axioms important_forces_root
end KiwiLean.R404.Triangular.PivotalTest
