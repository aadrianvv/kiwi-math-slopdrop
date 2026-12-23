import KiwiLean.S0002.UniformSpeedJet
import KiwiLean.S0002.SpeedObservables
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Uniform integrated Taylor estimate for every centrally antipodal
absolutely continuous loop of arbitrary positive constant round speed.
The factor multiplying the cubic error is the loop's true round length. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Filter Metric MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform cubic remainder for the literal induced length, not an
energy functional postulated to agree with it. -/
theorem inducedLength_taylor (F : E→ℝ) (hF : ContDiff ℝ 3 F) :
    ∃ C : ℝ,0≤C ∧ ∀ε : ℝ,|ε|≤1 →∀ c : RoundSpeedLoop E,
    |inducedLength F ε c-c.speed*((2*π)+
      ε*(∫ t in (0:ℝ)..2*π,jet₁ F (unitPair c t))+
      ε^2*(∫ t in (0:ℝ)..2*π,jet₂ F (unitPair c t)))|≤c.speed*(2*π)*C*|ε|^3 := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have ck : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have one : ContDiff ℝ 1 F := hF.of_le (by decide)
  obtain ⟨D,dB⟩ := ck.exists_bound_of_continuousOn (observable_continuity F one 0).1.continuousOn
  obtain ⟨C,c0,bnd⟩ := uniform_unit_speed_taylor F hF D
  refine ⟨C,c0,?_⟩
  intro ε hε c
  obtain ⟨_,j,k,a⟩ := observable_continuity F one ε
  let J (t) := jet₁ F (unitPair c t)
  let H (t) := jet₂ F (unitPair c t)
  let A (t) := speedDensity F ε (unitPair c t)
  have ji : IntervalIntegrable J volume 0 (2*π) := observable_integrable c j
  have hi : IntervalIntegrable H volume 0 (2*π) := observable_integrable c k
  have ai : IntervalIntegrable A volume 0 (2*π) := observable_integrable c a
  have P : 0≤2*π := by positivity
  have rem : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)), ‖A t-(1+ε*J t+ε^2*H t)‖≤C*|ε|^3 := by
    filter_upwards [unitPair_on c] with t ht
    let u := (unitPair c t).1
    let z := (unitPair c t).2
    have u1 : ‖u‖=1 := by simpa [u,mem_sphere,dist_zero_right] using ht.1
    have z1 : ‖z‖=1 := by simpa [z,mem_sphere,dist_zero_right] using ht.2
    have h := bnd u u1.le z z1.le _ (dB _ ht) ε hε
    rw [Real.norm_eq_abs]
    let d := slope F (unitPair c t)
    change |unitSpeedFactor F u z d ε-(1+ε*(F u-F z)+ε^2*(twiceSecond F u z d/2))|≤_
    rw [show ε^2*(twiceSecond F u z d/2)=ε^2/2*(twiceSecond F u z d) by ring];exact h
  have big := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a:=(0:ℝ)) (b:=2*π) (f:=fun t ↦ A t-(1+ε*J t+ε^2*H t)) (C:=C*|ε|^3) (by
      rw [uIoc_of_le P,←ae_restrict_iff' measurableSet_Ioc];exact rem)
  have iJ : IntervalIntegrable (fun t ↦ 1+ε*J t) volume 0 (2*π) := intervalIntegrable_const.add (ji.const_mul ε)
  have pI : IntervalIntegrable (fun t ↦ 1+ε*J t+ε^2*H t) volume 0 (2*π) := iJ.add (hi.const_mul (ε^2))
  rw [intervalIntegral.integral_sub ai pI,intervalIntegral.integral_add
    iJ (hi.const_mul (ε^2)),
    intervalIntegral.integral_add intervalIntegrable_const (ji.const_mul ε),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_of_nonneg P] at big
  rw [inducedLength_eq F (one.differentiable (by decide))]
  change |c.speed*(∫ t in (0:ℝ)..2*π,A t)-c.speed*((2*π)+
    ε*(∫ t in (0:ℝ)..2*π,J t)+ε^2*(∫ t in (0:ℝ)..2*π,H t))|≤_
  rw [←mul_sub,abs_mul,abs_of_pos c.pos]
  exact (mul_le_mul_of_nonneg_left big c.pos.le).trans_eq (by ring)

#print axioms inducedLength_taylor
end
end KiwiLean.S0002.Pullback
