import KiwiLean.R398.StopMotion

/-!
# Tip motion and clock consumption

The lift w is signed. First and second moments of w determine the
angular moments used above; the lower bound on mean clock consumption
is already forced by the disjunctive block stop.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

structure Driving (B : Block) (ε K A : ℝ) (w : Config → ℝ) : Prop where
  gap : ε ≤ 2*π-B.start.angle
  jump : ∀ ω ∈ B.cell, Jump (mesh ε) K B.start (B.next ω)
  integrable : IntegrableOn w B.cell (siteLaw critical)
  second_int : IntegrableOn (fun ω => w ω ^ 2) B.cell (siteLaw critical)
  tip : ∀ ω ∈ B.cell, |w ω| ≤ 2*mesh ε
  stop : ∀ ω ∈ B.cell, mesh ε ^ 2 ≤ w ω ^ 2 + dt B.start (B.next ω)
  left : B.start.angle ≤ 2*K*mesh ε → ∀ ω ∈ B.cell, w ω ≤ dx B.start (B.next ω)
  shift : 2*K*mesh ε ≤ B.start.angle → ∀ ω ∈ B.cell,
    |centered B.start (B.next ω) - w ω| * distEnd B.start.angle ^ 2 ≤
      A * mesh ε * dt B.start (B.next ω)
  mean : |B.total w| ≤ A * mesh ε ^ 3 * B.mass
  second : |B.total (fun ω => w ω ^ 2) - 6*B.time| ≤ A * mesh ε ^ 3 * B.mass

def speedC : ℝ := 1/1000
theorem speedC_pos : 0 < speedC := by unfold speedC;norm_num

def drivingD (A : ℝ) := A * (3+π^2+π) + 2*(π+1)*(5+π)

theorem drivingD_ge {A : ℝ} (ap : 0 ≤ A) : A ≤ drivingD A := by
  unfold drivingD
  linarith only [show 0 ≤ A * (2+π^2+π) by positivity,
    show 0 ≤ 2*(π+1)*(5+π) by positivity]

namespace Driving

variable {B : Block} {ε K A : ℝ} {w : Config → ℝ} (drv : Driving B ε K A w)
include drv

theorem clock_consume (test : B.Testable) :
    mesh ε ^ 2 * B.mass ≤ B.total (fun ω => w ω ^ 2) + B.time := by
  have cmp := setIntegral_mono_on (integrable_const (mesh ε ^ 2)).integrableOn
    (drv.second_int.add (test.2.2 (dt B.start))) test.1 drv.stop
  rw [setIntegral_const,smul_eq_mul] at cmp
  rw [mul_comm]
  exact cmp.trans_eq (integral_add drv.second_int (test.2.2 (dt B.start)))

theorem clock_lower (test : B.Testable) (tiny : A*mesh ε ≤ 1/100) :
    1/8 * mesh ε ^ 2 * B.mass ≤ B.time := by
  have mp := B.mass_nonneg
  have q := mul_le_mul_of_nonneg_right tiny (mul_nonneg (sq_nonneg (mesh ε)) mp)
  linarith only [q,drv.clock_consume test,(abs_le.mp drv.second).2,
    mul_nonneg (sq_nonneg (mesh ε)) mp]

theorem tip_energy (test : B.Testable) (tiny : A*mesh ε ≤ 1/100) :
    1/2 * mesh ε ^ 2 * B.mass ≤ B.total (fun ω => w ω ^ 2) := by
  have mp := B.mass_nonneg
  have q := mul_le_mul_of_nonneg_right tiny (mul_nonneg (sq_nonneg (mesh ε)) mp)
  linarith only [q,drv.clock_lower test tiny,(abs_le.mp drv.second).1,
    mul_nonneg (sq_nonneg (mesh ε)) mp]

theorem floor (test : B.Testable) (ap : 0 ≤ A) (ep : 0 < ε)
    (near : B.start.angle ≤ 2*K*mesh ε) :
    -(drivingD A * mesh ε ^ 3 * B.mass) ≤ B.speed := by
  have mp := B.mass_nonneg
  have up := mesh_pos ep
  have le : B.total w ≤ B.speed :=
    setIntegral_mono_on drv.integrable (test.2.2 (dx B.start)) test.1 (drv.left near)
  linarith only [le,(abs_le.mp drv.mean).1,mul_le_mul_of_nonneg_right (drivingD_ge ap)
    (by positivity : 0 ≤ mesh ε ^ 3 * B.mass)]

end Driving

end
end KiwiLean.R398.Arm.Transform.Stop
