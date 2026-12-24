import KiwiLean.R398.StopRamp

/-!
# Integrating the potential inequalities over a history cell
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

def Block.energy (B : Block) := B.mean (fun w => dx B.start w ^ 2)
def Block.speed (B : Block) := B.mean (dx B.start)
def Block.time (B : Block) := B.mean (dt B.start)
def Block.error (B : Block) := B.mean (centered B.start)

namespace Block.Testable

variable {B : Block} (test : B.Testable)

include test

theorem mono {f g : State → ℝ} (le : ∀ ω ∈ B.cell, f (B.next ω) ≤ g (B.next ω)) :
    B.mean f ≤ B.mean g := setIntegral_mono_on (test.2.2 f) (test.2.2 g) test.1 le

theorem eq {f g : State → ℝ} (same : ∀ ω ∈ B.cell, f (B.next ω) = g (B.next ω)) :
    B.mean f = B.mean g := setIntegral_congr_fun test.1 fun ω mem => same ω mem

theorem difference (f g : State → ℝ) (a : ℝ) :
    B.mean (fun w => f w - a * g w) = B.mean f - a * B.mean g := by
  unfold mean
  rw [integral_sub (test.2.2 f) (test.2.2 (fun w => a * g w)),integral_const_mul]

theorem combination (f g : State → ℝ) (a b : ℝ) :
    B.mean (fun w => a * f w + b * g w) = a * B.mean f + b * B.mean g := by
  unfold mean
  rw [integral_add (test.2.2 (fun w => a * f w)) (test.2.2 (fun w => b * g w)),
    integral_const_mul,integral_const_mul]

theorem center : B.error = B.speed - cot (B.start.angle/2) * B.time :=
  test.difference _ _ _

theorem time_nonneg {ε K D : ℝ} (mom : Moments B ε K D) : 0 ≤ B.time := by
  have h := test.mono (f := fun _ => 0) (g := dt B.start) (fun ω mem => (mom.jump ω mem).elapsed)
  simpa [mean,time] using h

theorem energy_bound {ε K D : ℝ} (mom : Moments B ε K D) :
    B.energy ≤ K^2 * mesh ε^2 * B.mass := by
  have h := test.mono (f := fun w => dx B.start w^2) (g := fun _ => (K*mesh ε)^2) (by
    intro ω mem
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (mom.jump ω mem).angle 2)
  change B.energy ≤ B.mean (fun _ => (K*mesh ε)^2) at h
  rw [mean,setIntegral_const,smul_eq_mul] at h
  unfold mass
  linarith only [h]

theorem increase {h : ℝ} (p : 0 < h) :
    slope h B.start.angle * B.speed - B.energy ≤ B.delta (psi h) := by
  have u := test.mono (f := fun w => slope h B.start.angle * dx B.start w + (-1) * dx B.start w^2)
    (g := fun w => psi h w - psi h B.start)
    (by intro ω _;simpa only [neg_one_mul,← sub_eq_add_neg] using psi_step p B.start (B.next ω))
  rw [test.combination (dx B.start) (fun w => dx B.start w^2),neg_one_mul,← sub_eq_add_neg] at u
  exact u

theorem gain {h : ℝ} (x : B.start.angle ≤ h) (y : ∀ ω ∈ B.cell, (B.next ω).angle ≤ h) :
    B.delta (psi h) = slope h B.start.angle * B.speed + curve h * B.energy := by
  exact (test.eq (f := fun w => psi h w - psi h B.start)
    (g := fun w => slope h B.start.angle * dx B.start w + curve h * dx B.start w^2)
    (fun ω mem => psi_layer x (y ω mem))).trans
      (test.combination (dx B.start) (fun w => dx B.start w^2) _ _)

end Block.Testable

end
end KiwiLean.R398.Arm.Transform.Stop
