import KiwiLean.R007.ExactAreaTaylor
import KiwiLean.R007.ActualSidePrice
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Identifies the true exponential-family center and the limiting
Gaussian density with the previously checked literal Durfee target
and the explicitly computed ordinary single-atom area price. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set Finset SideCLT
open scoped ENNReal NNReal Topology

theorem physical_center_exact {M:ℝ}(p:0<M)(d:ℕ):typicalArea d (-1/M)=targetArea M d:=by
  unfold typicalArea targetArea first
  congr 2
  apply sum_congr rfl
  intro i _
  let a:ℝ:=(i:ℝ)+1
  have P:0<a/M:=div_pos (by dsimp[a];positivity) p
  have E:exp (a/M)≠0:=(exp_pos _).ne'
  have Q:exp (a/M)-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr P)).ne'
  unfold ell₁
  change a*exp (a*(-1/M))/(1-exp (a*(-1/M)))=a/(exp (a/M)-1)
  rw [show a*(-1/M)= -(a/M) by ring,exp_neg]
  have F:1-(exp (a/M))⁻¹≠0:=by
    intro h;apply Q;field_simp [E] at h;linarith
  field_simp [E,Q,F]

theorem physical_density_exact (u:ℝ):
    gaussianPDFReal 0 ⟨2*clock b,mul_nonneg (by norm_num) (clock_positive (Real.log_pos (by norm_num : (1:ℝ)<2))).le⟩ (-(4*b)*u)=conditionalPrice u:=by
  let v:=clock b
  have P:0<v:=clock_positive (Real.log_pos (by norm_num))
  have C:(sqrt (2*Real.pi*(2*v)))⁻¹=(sqrt 2)⁻¹*sqrt (2*Real.pi)/(2*Real.pi)/sqrt v:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only[inv_pow,mul_pow,div_pow,sq_sqrt (by positivity:0≤2*Real.pi*(2*v)),sq_sqrt (by norm_num:0≤(2:ℝ)),
      sq_sqrt (by positivity:0≤2*Real.pi),sq_sqrt P.le]
    field_simp [P.ne',pi_pos.ne']
  have D: - (-(4*b)*u)^2/(2*(2*v))= -(((4*b)*u/sqrt v)/sqrt 2)^2/2:=by
    rw [div_pow,div_pow,sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt P.le]
    ring
  change (sqrt (2*Real.pi*(2*v)))⁻¹*exp (- (-(4*b)*u-0)^2/(2*(2*v)))=_
  rw[sub_zero,D,C]
  unfold conditionalPrice
  change _=(sqrt 2)⁻¹*(sqrt (2*Real.pi)*exp _)/(2*Real.pi)/sqrt v
  ring

#print axioms physical_center_exact
#print axioms physical_density_exact
end KiwiLean.R007.BlockFourier.Temperature

