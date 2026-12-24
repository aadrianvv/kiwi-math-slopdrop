import KiwiLean.R033.BrownianCovariance
import KiwiLean.R033.PathLaw
import KiwiLean.R033.TruncatedCorrelation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! An actual continuous Kac reference window driven by a single ordinary
Brownian path; its readouts and the path controlling its block height
are jointly realized. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Interval Topology

theorem pulse_spatial_uniform {a y:ℝ} (ha:0<a) (ay:a≤y) (t:ℝ):
    pulse t y≤sqrt 2/sqrt a:=by
  have hy:0<y:=ha.trans_le ay
  have P:blockProfile (log y) t≤1:=by unfold blockProfile;split_ifs with h <;>apply exp_le_one_iff.mpr <;>linarith
  apply (le_div_iff₀ (sqrt_pos_of_pos ha)).mpr
  exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ay) (pulse_nonneg t y)).trans
    ((normalized_pulse_bound hy t).trans ((mul_le_mul_of_nonneg_left P (sqrt_nonneg 2)).trans_eq (mul_one _)))
theorem brownianPulse_continuous (F:FBM (1/2)) {a b:ℝ} (ha:0<a) (ab:a<b) (w:F.Ω):
    Continuous (fun t=>brownianPulse F ab.le t w):=by
  let W:=fun y=>F.B (y-a) w
  have cw:Continuous W:=(F.paths w).comp (continuous_id.sub continuous_const)
  have sup(y:ℝ)(hy:y∈Icc a b):|W y|≤‖F.block (b-a) w‖:=by
    change |F.B (y-a) w|≤_
    rw [←F.block_rescale (sub_pos.mpr ab) (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a)]
    exact (F.block (b-a) w).norm_coe_le_norm _
  have ct(y:ℝ):Continuous fun t:ℝ=>pulse t y:=by unfold pulse;fun_prop
  have ci:Continuous (fun t=>∫y in a..b,pulse t y*W y):=by
    apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>sqrt 2/sqrt a*‖F.block (b-a) w‖)
    · intro t;exact ((pulse_y_cont t).mul cw).aestronglyMeasurable
    · intro t;apply ae_of_all;intro y hy;rw [uIoc_of_le ab.le] at hy
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pulse_nonneg _ _)]
      exact mul_le_mul (pulse_spatial_uniform ha hy.1.le t) (sup _ ⟨hy.1.le,hy.2⟩) (abs_nonneg _) (by positivity)
    · exact intervalIntegrable_const
    · apply ae_of_all;intro y _;exact (ct y).mul continuous_const
  have eq:(fun t=>brownianPulse F ab.le t w)=(fun t=>pulse t b*W b+exp (-t)*(∫y in a..b,pulse t y*W y)):=
    funext fun t=>brownianPulse_physical F ab t w
  rw [eq];exact ((ct b).mul continuous_const).add ((continuous_exp.comp continuous_neg).mul ci)

def brownianWindow (F:FBM.{0} (1/2)) {a b:ℝ} (ha:0<a) (ab:a<b):PathLaw (windowKernel a b) where
  Ω:=F.Ω
  μ:=F.μ
  X:=brownianPulse F ab.le
  meas:=brownianPulse_meas F ab.le
  cont:=brownianPulse_continuous F ha ab
  gaussian:=brownianPulse_gaussian F ab.le
  mean:=brownianPulse_centered F ab
  covar:=by
    intro s t
    simp only [covariance,brownianPulse_centered F ab,sub_zero]
    rw [brownianPulse_second F ab s t]
    rw [show (fun y=>pulse t y*pulse s y)=(fun y=>pulse s y*pulse t y) by funext y;ring]
    exact window_gram s t a b
#print axioms brownianWindow
end KiwiLean.R033
