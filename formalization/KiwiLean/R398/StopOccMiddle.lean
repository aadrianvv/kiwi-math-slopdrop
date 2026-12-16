import KiwiLean.R398.StopOccLayer

/-!
# Occupation cost between the reflecting layer and a fixed angle

Here x cot(x/2) ≥ 1. Choosing the layer parameter larger than the
angular error divided by the clock speed absorbs half of this drift.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem Block.charge_nonneg (B : Block) {ε : ℝ} (ep : 0 < ε) : 0 ≤ B.occupation ε :=
  div_nonneg (B.work_nonneg ε) (le_max_of_le_right (mesh_pos ep).le)

theorem Motion.mid_speed {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (test : B.Testable) (active : B.Active) (ep : 0 < ε) (kp : 1 ≤ K) (cp : 0 < c)
    (absorb : D ≤ c*K) (far : 2*K*mesh ε ≤ B.start.angle) (low : B.start.angle ≤ 1/4) :
    c/2 * B.occupation ε ≤ B.speed := by
  have p := zero_lt_one.trans_le kp
  have u := mesh_pos ep
  have mp := B.mass_nonneg
  have le : mesh ε ≤ B.start.angle := by nlinarith
  have xp := u.trans_le le
  have f : |B.error| * distEnd B.start.angle^2 ≤ D * mesh ε^3 * B.mass := m.first far
  rw [distEnd,min_eq_left (by linarith [two_le_pi] :
    B.start.angle ≤ 2*π-B.start.angle)] at f
  have bound : D * mesh ε ≤ c/2 * B.start.angle := by
    linarith only [mul_le_mul_of_nonneg_right absorb u.le,mul_le_mul_of_nonneg_left far cp.le]
  have err : |B.error| * B.start.angle ≤ c/2 * mesh ε^2 * B.mass := by
    apply le_of_mul_le_mul_right _ xp
    linarith only [f,mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ mesh ε^2 * B.mass)]
  have t := mul_le_mul_of_nonneg_right (cot_mid xp low) (test.time_nonneg m.toMoments)
  rw [Block.occupation,Block.work,ite_eq_left active,max_eq_left le,
    ← mul_div_assoc,div_le_iff₀ xp]
  rw [test.center] at err
  linarith only [m.tick,t,err,
    mul_le_mul_of_nonneg_right (neg_le_abs (B.speed - cot (B.start.angle/2) * B.time)) xp.le]

theorem Motion.mid_increase {B : Block} {ε K D c : ℝ} (m : Motion B ε K D c)
    (test : B.Testable) (active : B.Active) (ep : 0 < ε) (kp : 1 ≤ K) (cp : 0 < c)
    (absorb : D ≤ c*K) (far : 2*K*mesh ε ≤ B.start.angle) (low : B.start.angle ≤ 1/4) :
    reward K c * B.occupation ε ≤ B.delta (psi (width ε K)) + K^2 * B.work ε := by
  have p := zero_lt_one.trans_le kp
  have w := width_pos ep kp
  have r : reward K c ≤ c/8 := by
    rw [reward,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have b := m.mid_speed test active ep kp cp absorb far low
  have a := slope_mid w (by unfold width;linarith) low
  have nn := B.charge_nonneg ep
  have ss := mul_le_mul a b (mul_nonneg (by positivity) nn) (by linarith)
  have e : B.energy ≤ K^2 * B.work ε := by
    rw [Block.work,ite_eq_left active]
    linarith only [test.energy_bound m.toMoments]
  linarith only [test.increase w,ss,e,mul_le_mul_of_nonneg_right r nn]

end
end KiwiLean.R398.Arm.Transform.Stop
