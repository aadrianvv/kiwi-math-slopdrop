import KiwiLean.R033.PrimitiveProfile
/-! Separate the logarithmically long core of a block perturbation from
two uniformly priced translated exponential tails. This retains both
different exponents of the genuine Kac pulse. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Real Set
def leftCut (s D:ℝ):ℝ:=s-log (1+D)/2
def rightCut (s D:ℝ):ℝ:=s+2*log (1+D)
def unitTail (r t:ℝ):ℝ:=exp (-(1/2:ℝ)*|t-r|)
theorem asymmetric_cut_length (s D:ℝ):rightCut s D-leftCut s D=(5/2:ℝ)*log (1+D):=by unfold leftCut rightCut;ring
theorem profile_residual {D:ℝ} (hd:0≤D) (s t:ℝ) (outside:t∉Icc (leftCut s D) (rightCut s D)):
    D*blockProfile s t ≤ unitTail (leftCut s D) t+unitTail (rightCut s D) t:=by
  have pos:0<1+D:=by linarith only [hd]
  have lg:0≤log (1+D):=log_nonneg (by linarith only [hd])
  have leD:D≤exp (log (1+D)):=by rw [exp_log pos];linarith
  by_cases side:t<leftCut s D
  · have ts:t<s:=by unfold leftCut at side;linarith
    rw [blockProfile,ite_eq_right (not_le.mpr ts)]
    have e:log (1+D)+(-2*(s-t))= -2*(leftCut s D-t):=by unfold leftCut;ring
    apply (mul_le_mul_of_nonneg_right leD (exp_pos _).le).trans
    rw [←exp_add,e]
    refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
    unfold unitTail;rw [abs_of_nonpos (sub_nonpos.mpr side.le)]
    apply exp_le_exp.mpr;linarith only [side]
  · have val:rightCut s D<t:=lt_of_not_ge (fun h=>outside ⟨le_of_not_gt side,h⟩)
    have st:s≤t:=by unfold rightCut at val;linarith
    rw [blockProfile,ite_eq_left st]
    apply (mul_le_mul_of_nonneg_right leD (exp_pos _).le).trans
    rw [←exp_add]
    refine le_trans ?_ (le_add_of_nonneg_left (exp_pos _).le)
    unfold unitTail;rw [abs_of_nonneg (sub_nonneg.mpr val.le)]
    apply exp_le_exp.mpr;unfold rightCut;linarith
#print axioms profile_residual
end KiwiLean.R033
