import KiwiLean.R007.ExactTemperaturePrices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! An actual temperature perturbation on the CLT scale. Use an integer
twelfth-root R of the temperature to avoid any roundoff on marked
insertions: R^4 steps, R^7 occupation tolerance, and Chernoff tilt
R^-3. The output bills have no dependence on the individual arrays. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical

def polyError (A B b r:ℝ):=2*(B*r^12+1)*exp (-(r/8)+8*(exp b+1)*A*B*(1+log (B*r^12)))
def occupationError (B r:ℝ):=2*exp (-r/B)
def insertionFactor (c b r:ℝ):=exp (4/(c*exp (-b)*r))

theorem scalar_scale_bills {M a b A B c:ℝ} {d R:ℕ} (p:0<M) (r4:4≤R)
    (pa:1/2≤a) (a2:a≤2) (pc:0<c)(pb:0<B)(pA:0≤A)
    (bounded:(d:ℝ)/M≤b) (boundeda:(d:ℝ)/(a*M)≤b)
    (du:(d:ℝ)≤B*(R:ℝ)^12) (dl:c*(R:ℝ)^12≤d)
    (mu:M≤B*(R:ℝ)^12) (small:|a-1| ≤ A/(R:ℝ)^6):
    let E:=signPrice p d;let E':=signPrice (mul_pos (by linarith only[pa] : 0<a) p) d
    let F:=insertionFactor c b R;let D:=polyError A B b R;let U:=occupationError B R
    E≤F*(E'+D)+U ∧ E'≤F*(E+D)+U :=by
  intro E E' F D U
  let r:ℝ:=R
  have r₀:0<r:=by dsimp only[r];exact_mod_cast (show 0<R by omega)
  have r1:1≤r:=by dsimp only[r];exact_mod_cast (show 1≤R by omega)
  have dr:0<(d:ℝ):=lt_of_lt_of_le (by positivity:0<c*r^12) dl
  have dn:0<d:=by exact_mod_cast dr
  have d1:(1:ℝ)≤d:=by exact_mod_cast dn
  have a0:0<a:=by linarith only [pa]
  have u4:4≤r^3:=(by dsimp only[r];exact_mod_cast r4 : (4:ℝ)≤r).trans (by simpa only [pow_one] using pow_le_pow_right₀ r1 (by decide:1≤3))
  have s4:(0:ℝ)≤r^4:=by positivity
  have ra:r^4≤r^7:=pow_le_pow_right₀ r1 (by decide:4≤7)
  have u1:2*(r^4/8)≤a*(R^4:ℕ):=by push_cast;change _≤a*r^4;nlinarith only[mul_le_mul_of_nonneg_right pa s4,s4]
  have u2:2*(r^4/8)≤(R^4:ℕ):=by push_cast;change _≤r^4;linarith
  have H:=signs_at_two_temperatures dn p a0 a2 bounded boundeda (t:=1/r^3) (by positivity)
    ((div_le_div_of_nonneg_left zero_le_one (by norm_num:0<(4:ℝ)) u4)) (v:=r^7) (by positivity) (R^4) u1 u2
  have C:0≤8*(exp b+1)*A*B:=by positivity
  have lpos:0≤1+log d:=by linarith [log_nonneg d1]
  have v: (1/r^3)^2*(8*(exp b+1)*|a-1| *M)≤8*(exp b+1)*A*B:=by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left small (by positivity:0≤8*(exp b+1))) mu p.le (by positivity)) (by positivity:0≤(1/r^3)^2)).trans_eq
    field_simp [r₀.ne']; ring
  have DB:2*(d+1)*exp (-(1/r^3)*(r^4/8)+(1/r^3)^2*(8*(exp b+1)*|a-1| *M*(1+log d)))≤D:=by
    apply mul_le_mul (by gcongr) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    have h:1+log (d:ℝ)≤1+log (B*r^12):=by gcongr
    have V:=mul_le_mul v h lpos C
    have V':-(1/r^3)*(r^4/8)=-(r/8):=by field_simp [r₀.ne']
    rw[V'];nlinarith only [V]
  have FB:exp (2*((R^4:ℕ):ℝ)*(r^7+(R^4:ℕ))/((d:ℝ)*exp (-b)))≤F:=by
    apply exp_le_exp.mpr
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change 2*r^4*(r^7+r^4)*(c*exp (-b)*r)≤4*((d:ℝ)*exp (-b))
    have L:=mul_le_mul_of_nonneg_right (show r^7+r^4≤2*r^7 by linarith) (show 0≤2*r^4*(c*exp (-b)*r) by positivity)
    have W:=mul_le_mul_of_nonneg_right dl (show 0≤4*exp (-b) by positivity)
    nlinarith only[L,W]
  have UB:2*exp (-2*(r^7)^2/(d:ℝ))≤U:=by
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    apply (div_le_div_iff₀ dr pb).mpr
    have V:=mul_le_mul_of_nonneg_right du r₀.le
    have Z:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r1 (by decide:13≤14)) pb.le
    nlinarith only [V,Z,mul_nonneg (pow_nonneg r₀.le 14) pb.le]
  have n₁:0≤E:=measureReal_nonneg
  have n₂:0≤E':=measureReal_nonneg
  have dd:0≤2*((d:ℝ)+1)*exp (-(1/r^3)*(r^4/8)+(1/r^3)^2*(8*(exp b+1)*|a-1| *M*(1+log d))):=by positivity
  constructor
  · exact H.1.trans (add_le_add (mul_le_mul FB (add_le_add le_rfl DB) (add_nonneg n₂ dd) (exp_pos _).le) UB)
  · exact H.2.trans (add_le_add (mul_le_mul FB (add_le_add le_rfl DB) (add_nonneg n₁ dd) (exp_pos _).le) UB)

#print axioms scalar_scale_bills
end KiwiLean.R007.BlockFourier.Temperature


