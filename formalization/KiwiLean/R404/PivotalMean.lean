import KiwiLean.R404.PivotalExpMove

/-! # Integrating the four-arm angular weight

The two driving moments extracted from the Cardy tests suffice. The
calculation is on a history cell and does not divide by its mass. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy

theorem Wide.coefficients {L p : ℝ} {z : Triple}
    (h : Wide L z) (pos : 1 ≤ L) (p0 : 0 ≤ p) (p1 : p ≤ 1) :
    |firstTip p z| ≤ 2*L^3 ∧ |secondTip p z| ≤ 9*L^3 := by
  obtain ⟨a,b,_⟩ := h.bounds pos
  have lp := zero_lt_one.trans_le pos
  have mp := mass_pos p z
  have m := mass_le_one (h.apart pos) p0
  have q : |p*k z| ≤ 2*L := by
    rw [abs_mul,abs_of_nonneg p0]
    exact (mul_le_mul p1 a (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have c : |p*cost z| ≤ 5*L^2 := by
    rw [abs_mul,abs_of_nonneg p0]
    exact (mul_le_mul p1 b (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  constructor
  · rw [firstTip,abs_mul,abs_neg,abs_of_pos mp]
    have w := mul_le_mul q m mp.le (by positivity)
    linarith only [w,pow_le_pow_right₀ pos (by decide : 1 ≤ 3)]
  rw [secondTip,abs_mul,abs_of_pos mp]
  have r := (abs_sub ((p*k z)^2) (p*cost z)).trans (add_le_add
    (show |(p*k z)^2| ≤ (2*L)^2 by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) q 2) c)
  linarith only [mul_le_mul r m mp.le (by positivity),pow_le_pow_right₀ pos (by decide : 2 ≤ 3)]

def nextWeight (Q : Block) (y : Config → Triple) (α p : ℝ) (ω : Config) :=
  exp (α*dt Q.start (Q.next ω)) * mass p (y ω)

structure Observations (Q : Block) (z : Triple) (y : Config → Triple)
    (w : Config → ℝ) (L ε K A : ℝ) : Prop where
  test : Q.Testable
  drive : Driving Q ε K A w
  ap : 0 ≤ A
  small : 10000*(L*mesh ε) ≤ 1
  pos : 1 ≤ L
  ep : 0 < ε
  wide : Wide L z
  arcs : ∀ ω ∈ Q.cell, ArcMove L (mesh ε) z (y ω) (w ω) (dt Q.start (Q.next ω))
  integrable : ∀ g : ℝ → Triple → ℝ, IntegrableOn
    (fun ω => g (dt Q.start (Q.next ω)) (y ω)) Q.cell (siteLaw critical)

def budget (Q : Block) (L ε A : ℝ) := (110000+7*A)*L^3*mesh ε^3*Q.mass

namespace Observations
variable {Q : Block} {z : Triple} {y : Config → Triple} {w : Config → ℝ}
    {L ε K A : ℝ} (h : Observations Q z y w L ε K A)

include h

theorem integrated (p α : ℝ) :
    Q.total (fun ω => mass p z + firstTip p z * w ω + (secondTip p z/2)*w ω^2 +
      (α*mass p z+transport p z)*dt Q.start (Q.next ω)) =
    Q.mass*mass p z + firstTip p z*Q.total w +
      (secondTip p z/2)*Q.total (fun ω => w ω^2) + (α*mass p z+transport p z)*Q.time := by
  have a := h.drive.integrable.const_mul (firstTip p z)
  have b := h.drive.second_int.const_mul (secondTip p z/2)
  have c := (h.test.2.2 (dt Q.start)).const_mul (α*mass p z+transport p z)
  have d := (integrable_const (mass p z) (μ := (siteLaw critical).restrict Q.cell)).add a
  have d₁ : IntegrableOn (fun ω => mass p z + firstTip p z * w ω) Q.cell
      (siteLaw critical) := d
  have d₂ : IntegrableOn (fun ω => mass p z + firstTip p z * w ω + secondTip p z/2*w ω^2)
      Q.cell (siteLaw critical) := d.add b
  rw [Block.total,integral_add d₂ c,integral_add d₁ b,
    integral_add (integrable_const _) a,integral_const_mul,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul]
  rfl

set_option maxHeartbeats 600000 in
theorem expectation {p α : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a0 : 0 ≤ α) (a3 : α ≤ 3) :
    |Q.total (nextWeight Q y α p) - Q.mass*mass p z - drift α p z*Q.time| ≤
      budget Q L ε A := by
  have a := h.drive.integrable.const_mul (firstTip p z)
  have b := h.drive.second_int.const_mul (secondTip p z/2)
  have c := (h.test.2.2 (dt Q.start)).const_mul (α*mass p z+transport p z)
  have d := (integrable_const (mass p z) (μ := (siteLaw critical).restrict Q.cell)).add a
  have i : IntegrableOn (nextWeight Q y α p) Q.cell (siteLaw critical) :=
    h.integrable (fun t v => exp (α*t)*mass p v)
  have step := Block.scaled_diff (B := Q) zero_le_one i ((d.add b).add c)
    (C := 110000*L^3*mesh ε^3) (by
      intro ω mem
      rw [mul_one]
      convert (h.arcs ω mem).expansion h.small p0 p1 a0 a3 using 2
      simp only [nextWeight,Pi.add_apply]
      ring)
  change |Q.total (nextWeight Q y α p) - Q.total (fun ω =>
    mass p z + firstTip p z*w ω + (secondTip p z/2)*w ω^2 +
    (α*mass p z+transport p z)*dt Q.start (Q.next ω))| * 1 ≤ _ at step
  rw [h.integrated p α,mul_one] at step
  have lp := zero_lt_one.trans_le h.pos
  have qa := h.ap
  have up := mesh_pos h.ep
  have qp := Q.mass_nonneg
  obtain ⟨f,s⟩ := h.wide.coefficients h.pos p0 p1
  have g := mul_le_mul f h.drive.mean (abs_nonneg _) (by positivity)
  have j := mul_le_mul s h.drive.second (abs_nonneg _) (by positivity)
  rw [← abs_mul] at g j
  obtain ⟨l,r⟩ := abs_le.mp step
  obtain ⟨g₁,g₂⟩ := abs_le.mp g
  obtain ⟨j₁,j₂⟩ := abs_le.mp j
  unfold budget drift
  apply abs_le.mpr
  constructor <;> linarith only [l,r,g₁,g₂,j₁,j₂,show 0 ≤ A*L^3*mesh ε^3*Q.mass by positivity]

end Observations
#print axioms Observations.expectation
end KiwiLean.R404.Triangular.PivotalAngle
