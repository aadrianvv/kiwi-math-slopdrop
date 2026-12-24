import KiwiLean.R033.GaussianGlobalLower
import KiwiLean.R033.FourWindowExponent
import KiwiLean.P4b.PersistenceRate
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Filter Set Real KiwiLean.P4b
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem chartScale_eq (m:ℕ):
    let r:ℝ:=(parityMass/16)/((2*m:ℕ)+1)
    (2+r)/r=linearDegree (32/parityMass) m:=by
  dsimp [linearDegree]
  push_cast
  have K:=parityMass_pos
  have J:0<2*(m:ℝ)+1:=by positivity
  field_simp
  ring
theorem gaussian_avoidance_lower_exponent (h:NormalCoeffs a μ) (L:PathLaw stationary)
    {b ε:ℝ} (rate:HasRate L.samples L.μ b) (ep:0<ε):
    ∀ᶠm:ℕ in atTop,(parityMass/4)*(linearDegree (32/parityMass) m)^(-(4*b+ε))≤
      μ.real {ω|Avoid (kac (2*m+1) (fun j=>a j ω))} := by
  have ck:0<32/parityMass:=div_pos (by norm_num) parityMass_pos
  have P:=four_power_lower ck ep rate.1 rate.2
  filter_upwards [P,gaussian_avoidance_lower h L] with m lower last
  simp only [chartScale_eq] at last
  exact (mul_le_mul_of_nonneg_left lower (div_nonneg parityMass_pos.le (by norm_num))).trans last
#print axioms gaussian_avoidance_lower_exponent
end KiwiLean.R033
