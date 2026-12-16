import KiwiLean.R398.StopDriver

/-!
# The angular second moment at the one-sided endpoint

For |w| ≤ 2u and w ≤ dx, a quadratic inequality replaces a separate
positive-part second moment argument. No symmetry of the stopped tip
increment is needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem bounce_point {w u d : ℝ} (p : 0 < u) (small : |w| ≤ 2*u) (push : w ≤ d) :
    w^2 + 2*u*w ≤ 64*d^2 + u^2/16 := by
  rcases le_total w 0 with l|r
  · have a := mul_nonpos_of_nonpos_of_nonneg l
      (show 0 ≤ w+2*u by linarith [(abs_le.mp small).1])
    nlinarith [sq_nonneg d]
  · have b := (abs_le.mp small).2
    have e := mul_le_mul_of_nonneg_right b r
    nlinarith [sq_nonneg (8*d-u/4)]

theorem Driving.bounce_integrated {B : Block} {ε K A : ℝ} {w : Config → ℝ}
    (drv : Driving B ε K A w) (test : B.Testable) (ep : 0 < ε)
    (near : B.start.angle ≤ 2*K*mesh ε) :
    B.total (fun ω => w ω ^ 2) + 2*mesh ε*B.total w ≤
      64*B.energy + mesh ε^2/16*B.mass := by
  have a : IntegrableOn (fun ω => 2*mesh ε * w ω) B.cell (siteLaw critical) :=
    drv.integrable.const_mul _
  have b : IntegrableOn (fun ω => 64 * dx B.start (B.next ω) ^ 2) B.cell (siteLaw critical) :=
    test.2.2 (fun z => 64 * dx B.start z ^ 2)
  have c : IntegrableOn (fun _ => mesh ε^2/16) B.cell (siteLaw critical) :=
    (integrable_const _).integrableOn
  have cmp := setIntegral_mono_on (drv.second_int.add a) (b.add c) test.1
    (fun ω mem => bounce_point (mesh_pos ep) (drv.tip ω mem) (drv.left near ω mem))
  simp only [Pi.add_apply] at cmp
  rw [integral_add drv.second_int a,integral_add b c,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul] at cmp
  rw [mul_comm (mesh ε^2/16)]
  exact cmp

theorem Driving.bounce {B : Block} {ε K A : ℝ} {w : Config → ℝ}
    (drv : Driving B ε K A w) (test : B.Testable) (ep : 0 < ε)
    (small : ε ≤ 1) (tiny : A*mesh ε ≤ 1/100)
    (near : B.start.angle ≤ 2*K*mesh ε) :
    speedC * mesh ε ^ 2 * B.mass ≤ B.energy := by
  have mp := B.mass_nonneg
  have up := mesh_pos ep
  have us : mesh ε ≤ 1 := pow_le_one₀ ep.le small
  have q := mul_le_mul_of_nonneg_right tiny (mul_nonneg (sq_nonneg (mesh ε)) mp)
  have h : -(1/100 * mesh ε ^ 2 * B.mass) ≤ B.total w := by
    linarith only [q,(abs_le.mp drv.mean).1]
  have x := mul_le_mul_of_nonneg_left h up.le
  have y := mul_le_mul_of_nonneg_right us (mul_nonneg (sq_nonneg (mesh ε)) mp)
  unfold speedC
  linarith only [drv.bounce_integrated test ep near,drv.tip_energy test tiny,x,y,
    mul_nonneg (sq_nonneg (mesh ε)) mp]

end
end KiwiLean.R398.Arm.Transform.Stop
