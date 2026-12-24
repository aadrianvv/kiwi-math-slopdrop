import KiwiLean.R404.PivotalMean

/-! # One-block comparison for the critical four-arm exponent

The expected corrected angular weights bracket their starting values,
including the exact radial factor. The conditions require small mesh
relative to the least angular separation and the correction scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy

def testWeight (δ v : ℝ) (z : Triple) := mass 1 z + v*correction δ z

def futureWeight (Q : Block) (y : Config → Triple) (δ v : ℝ) (ω : Config) :=
  exp (5/4*dt Q.start (Q.next ω)) *
    testWeight δ (v * exp (δ*dt Q.start (Q.next ω))) (y ω)

@[simp] theorem mass_zero (z : Triple) : mass 0 z = 1 := by simp [mass]
@[simp] theorem drift_zero (z : Triple) (α : ℝ) : drift α 0 z = α := by
  simp [drift,secondTip,transport]

namespace Observations
variable {Q : Block} {z : Triple} {y : Config → Triple} {w : Config → ℝ}
    {L ε K A : ℝ} (h : Observations Q z y w L ε K A)
include h

theorem future_total (δ v : ℝ) :
    Q.total (futureWeight Q y δ v) =
    Q.total (nextWeight Q y (5/4) 1) + v *
      (Q.total (nextWeight Q y (5/4+δ) 0) + Q.total (nextWeight Q y (5/4+δ) (1/2)) -
       factor δ * Q.total (nextWeight Q y (5/4+δ) 1)) := by
  let D := fun p => nextWeight Q y (5/4+δ) p
  have int (p : ℝ) : IntegrableOn (D p) Q.cell (siteLaw critical) :=
    h.integrable (fun t u => exp ((5/4+δ)*t)*mass p u)
  have f : IntegrableOn (nextWeight Q y (5/4) 1) Q.cell (siteLaw critical) :=
    h.integrable (fun t u => exp (5/4*t)*mass 1 u)
  have d : IntegrableOn (fun ω => D 0 ω + D (1/2) ω) Q.cell (siteLaw critical) :=
    (int 0).add (int _)
  have e : IntegrableOn (fun ω => D 0 ω + D (1/2) ω - factor δ * D 1 ω)
      Q.cell (siteLaw critical) := d.sub ((int _).const_mul _)
  have eq : futureWeight Q y δ v = fun ω => nextWeight Q y (5/4) 1 ω +
      v * (D 0 ω + D (1/2) ω - factor δ * D 1 ω) := by
    funext ω
    simp only [futureWeight,nextWeight,D,testWeight,correction,mass_zero,add_mul,exp_add]
    ring
  rw [eq,Block.total,integral_add f (e.const_mul v),integral_const_mul,
    integral_sub d ((int 1).const_mul _),integral_add (int 0) (int _),integral_const_mul]
  rfl

theorem time_room {v : ℝ} (vp : 0 ≤ v) (tiny : A*mesh ε ≤ 1/100)
    (room : 32*(110000+7*A)*L^3*mesh ε ≤ v) :
    0 ≤ Q.time ∧ 4*budget Q L ε A ≤ v*Q.time := by
  have a := h.drive.clock_lower h.test tiny
  have p := Q.mass_nonneg
  have q := mul_le_mul_of_nonneg_right room (mul_nonneg (sq_nonneg (mesh ε)) p)
  unfold budget
  exact ⟨le_trans (by positivity) a,by linarith only [q,mul_le_mul_of_nonneg_left a vp]⟩

set_option maxHeartbeats 600000 in
theorem comparison {δ v : ℝ} (dp : 0 < δ) (le : δ ≤ 1) (vp : 0 ≤ v) (v1 : v ≤ 1)
    (size : v * factor δ ≤ 1) (m : maximal z) (tiny : A*mesh ε ≤ 1/100)
    (room : 32*(110000+7*A)*L^3*mesh ε ≤ v) :
    Q.total (futureWeight Q y δ v) ≤ Q.mass * testWeight δ v z ∧
    Q.mass * testWeight δ (-v) z ≤ Q.total (futureWeight Q y δ (-v)) := by
  have apart := h.wide.apart h.pos
  have e := h.expectation (p := 1) (α := 5/4) zero_le_one le_rfl (by norm_num) (by norm_num)
  rw [fair_drift apart,zero_mul,sub_zero] at e
  have j (p : ℝ) (l : 0 ≤ p) (b : p ≤ 1) :=
    abs_le.mp (h.expectation (α := 5/4+δ) l b (by positivity) (by linarith))
  have a := j 0 le_rfl zero_le_one
  rw [mass_zero,drift_zero] at a
  have b := j (1/2) (by norm_num) (by norm_num)
  have c := j 1 zero_le_one le_rfl
  obtain ⟨tp,space⟩ := h.time_room vp tiny room
  have f : 0 < factor δ := div_pos (by norm_num) dp
  have neg := mul_le_mul_of_nonneg_right (strict_drift dp le apart m) (mul_nonneg vp tp)
  unfold correctionDrift at neg
  have massnn := Q.mass_nonneg
  have lpos := h.pos
  have ap := h.ap
  have up := mesh_pos h.ep
  have nn : 0 ≤ budget Q L ε A := by unfold budget; positivity
  have slack := mul_le_mul_of_nonneg_right v1 nn
  have slack' := mul_le_mul_of_nonneg_right size nn
  have u := mul_le_mul_of_nonneg_left a.2 vp
  have j' := mul_le_mul_of_nonneg_left b.2 vp
  have r := mul_le_mul_of_nonneg_left c.1 (mul_nonneg vp f.le)
  rw [h.future_total,h.future_total]
  unfold testWeight correction
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,space,neg,slack,slack',u,j',r]

end Observations
#print axioms Observations.comparison
end KiwiLean.R404.Triangular.PivotalAngle
