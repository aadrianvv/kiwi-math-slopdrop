import KiwiLean.R007.ShiftedGaussian
/-! Exact Fourier slice of a jointly Gaussian area and path statistic.
After conditioning the true lattice area the limiting characteristic
has the regression mean and Schur-complement variance, including a
zero residual variance; there is no nondegeneracy premise on the mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

def markedProfile(A B C ξ x:ℝ):ℂ:=phase (ξ*x)*(exp (-(A*x^2+2*B*x+C)/2):ℂ)
def markedSlice(A B C ξ:ℝ):ℂ:=(sqrt (2*Real.pi/A)*exp (-(ξ^2/A+(C-B^2/A))/2):ℝ)*phase (-ξ*B/A)

theorem integrated_marked_profile {A:ℝ}(ap:0<A)(B C ξ:ℝ):
    (∫x,markedProfile A B C ξ x)=markedSlice A B C ξ:=by
  let a:ℂ:=-((A/2:ℝ):ℂ);let b:ℂ:=-B+(ξ:ℂ)*Complex.I;let c:ℂ:=-((C/2:ℝ):ℂ)
  have an:a.re<0:=by dsimp[a];simp;linarith
  have P(x:ℝ):markedProfile A B C ξ x=Complex.exp (a*(x:ℂ)^2+b*(x:ℂ)+c):=by
    unfold markedProfile phase
    rw [Complex.ofReal_exp,←Complex.exp_add];congr 1;dsimp[a,b,c];push_cast;ring
  have rat:(Real.pi:ℂ) / -a=(((2*Real.pi/A):ℝ):ℂ):=by dsimp[a];push_cast;ring
  have S:((Real.pi:ℂ) / -a)^(1/2:ℂ)=(sqrt (2*Real.pi/A):ℂ):=by
    rw [rat,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    norm_num
  have rat2:c-b^2/(4*a)=((-(ξ^2/A+(C-B^2/A))/2:ℝ):ℂ)+((-ξ*B/A:ℝ):ℂ)*Complex.I:=by
    dsimp[a,b,c];push_cast
    have X:(A:ℂ)≠0:=by exact_mod_cast ap.ne'
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw[P];rw[integral_cexp_quadratic an b c,S,rat2,Complex.exp_add,←Complex.ofReal_exp]
  unfold markedSlice phase;push_cast;ring

#print axioms integrated_marked_profile
end KiwiLean.R007.BlockFourier.MacroBridge
