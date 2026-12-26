import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! The radial coefficient of the pulled-back Dirichlet energy.
For a cutoff χ with χ(1)=1 and χ(R)=0, the integral of the negative
derivative of χ(r)/r^(d-1) is precisely one, so the first variation
coefficient is (d-2)^2/2. Tangential-error and perturbation estimates
are separate from this actual integral computation. -/
namespace KiwiLean.S0003
open MeasureTheory Set
noncomputable section

def radialVariation (k : ℕ) (χ χd : ℝ → ℝ) (r : ℝ) :=
  (k:ℝ)*χ r/r^(k+1)-χd r/r^k

theorem radialVariation_deriv (k : ℕ) (χ χd : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hχ : HasDerivAt χ (χd r) r) :
    HasDerivAt (fun t => -χ t/t^k) (radialVariation k χ χd r) r := by
  have hh := hχ.neg.div (hasDerivAt_pow k r) (pow_ne_zero _ hr.ne')
  convert hh using 1
  unfold radialVariation
  cases k with
  | zero => simp
  | succ k =>
    push_cast
    simp only [Pi.neg_apply]
    field_simp [hr.ne']
    ring

theorem radialVariation_integral (k : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (χ χd : ℝ → ℝ) (hχ : ∀ r ∈ Icc 1 R, HasDerivAt χ (χd r) r)
    (hχ1 : χ 1=1) (hχR : χ R=0)
    (hint : IntervalIntegrable (radialVariation k χ χd) volume 1 R) :
    ∫ r in 1..R, radialVariation k χ χd r = 1 := by
  have hh : ∀ r ∈ uIcc 1 R, HasDerivAt (fun t => -χ t/t^k)
      (radialVariation k χ χd r) r := by
    intro r hr
    rw [uIcc_of_le hR] at hr
    exact radialVariation_deriv k χ χd r (by linarith [hr.1]) (hχ r hr)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hh hint]
  simp [hχ1,hχR]

theorem radial_first_variation_coefficient (d : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (χ χd : ℝ → ℝ) (hχ : ∀ r ∈ Icc 1 R, HasDerivAt χ (χd r) r)
    (hχ1 : χ 1=1) (hχR : χ R=0)
    (hint : IntervalIntegrable (radialVariation (d-1) χ χd) volume 1 R) :
    ∫ r in 1..R, (((d:ℝ)-2)^2/2)*radialVariation (d-1) χ χd r =
      ((d:ℝ)-2)^2/2 := by
  rw [intervalIntegral.integral_const_mul,
    radialVariation_integral (d-1) R hR χ χd hχ hχ1 hχR hint,mul_one]

#print axioms radialVariation_deriv
#print axioms radialVariation_integral
#print axioms radial_first_variation_coefficient
end
end KiwiLean.S0003
