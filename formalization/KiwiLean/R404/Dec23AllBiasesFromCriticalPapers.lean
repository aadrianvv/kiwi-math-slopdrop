import KiwiLean.R404.Dec23CriticalOnlyUniformFour
import KiwiLean.R404.Dec23CriticalPaperLimits
/-! Full compact moving P4 from two literal critical paper statements.
The ordinary four- and six-arm logarithmic limit here is a statement
about critical fields only, even when BOTH radii vary.
The alternate version uses the actual centre disk, with no collar premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Filter Real MeasureTheory PhysicalArm KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

theorem all_biases_from_critical_papers {D:ℝ→Set Site}{err a A:ℝ} (disks:DiskMasks D err)
    (paper:CriticalPaperLimits D) (ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤A):
    ∀Λ:ℝ,0≤Λ→∃K≥1,UniformFourBoxWindow Λ K:=
  every_physical_four_window_from_critical_orders disks (critical_orders_from_literature paper) ap one

def centerDisk (r:ℝ):Set Site:={x|euclideanRadius x≤r}
theorem centerDisk_masks : DiskMasks centerDisk 0:=
  ⟨le_rfl,fun _ _ _ h=>by simpa only [sub_zero] using h,fun _ _ _ h=>by simpa only [add_zero] using h⟩

theorem actual_center_disk_four_window {a A:ℝ} (paper:CriticalPaperLimits centerDisk) (ap:0<a)
    (one:∀ᶠ u:ℝ in atTop,a≤u^armExponent*diskProb u ∧ u^armExponent*diskProb u≤A):
    ∀Λ:ℝ,0≤Λ→∃K≥1,UniformFourBoxWindow Λ K:=
  all_biases_from_critical_papers centerDisk_masks paper ap one

#print axioms all_biases_from_critical_papers
#print axioms actual_center_disk_four_window
end KiwiLean.R404.Triangular.ArmMenger