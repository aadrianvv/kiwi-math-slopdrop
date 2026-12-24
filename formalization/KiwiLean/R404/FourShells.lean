import KiwiLean.R404.ShellStep
import KiwiLean.R404.ShellIteration

/-! Two-sided alternating four-arm bounds at one site control all
balanced four-arm shells, uniformly in the inner and outer radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger Switch

variable {d : ℝ} (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
include dp sharp

theorem balanced_four :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 2 z s t ≤ K*((s:ℝ)/t)^(5/4:ℝ) :=
  shell_power (fun _ => shell_step dp sharp)

theorem tests_of_six (six : AnnularTest 4 (33/16)) : AnnularTests :=
  ⟨four_test (fun _ => shell_step dp sharp),six⟩

#print axioms balanced_four
#print axioms tests_of_six
end KiwiLean.R404.Triangular.Shore
