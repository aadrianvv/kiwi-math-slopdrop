import Mathlib.Tactic
/-! Centering two block occupation tests without dropping either of
the two small arm probabilities. The joint coarse hit is kept intact. -/
namespace KiwiLean.R404.GPSOccupation

theorem centered_response_bound {ff hf fh hh a b D E k l : ℝ}
    (hh0 : 0≤hh) (b0 : 0≤b) (bE : b≤E) (k0 : 0≤k) (d0 : 0≤D)
    (fine : |ff-a*hf| ≤ k*D*hf) (coarse : |fh-a*hh| ≤ k*D*hh)
    (other : |hf-b*hh| ≤ l*E*hh) :
    |ff-a*hf-b*fh+a*b*hh| ≤ k*(2+l)*D*E*hh := by
  have up : hf≤(1+l)*E*hh := by
    have H:=(abs_sub_le_iff.mp other).1
    have B:=mul_le_mul_of_nonneg_right bE hh0
    nlinarith only [H,B]
  have F:=(mul_le_mul_of_nonneg_left up (mul_nonneg k0 d0))
  have C:=mul_le_mul_of_nonneg_left coarse b0
  have B:=mul_le_mul_of_nonneg_right bE (mul_nonneg (mul_nonneg k0 d0) hh0)
  calc |ff-a*hf-b*fh+a*b*hh| = |(ff-a*hf) - b*(fh-a*hh)| := by congr 1;ring
       _ ≤ |ff-a*hf|+|b*(fh-a*hh)| := abs_sub _ _
       _ ≤ k*(2+l)*D*E*hh := by rw [abs_mul,abs_of_nonneg b0];nlinarith only [fine,F,C,B]

#print axioms centered_response_bound
end KiwiLean.R404.GPSOccupation

