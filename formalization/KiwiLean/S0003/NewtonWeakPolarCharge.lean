import KiwiLean.S0003.BallAngularRead
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! Genuine weak point-charge normalization in a Euclidean chart. The
first derivative of the Newtonian kernel, after dividing by 2-d, reads
the test derivative against the vector ‖x‖^(1-d) x/‖x‖. Polar Fubini
cancels the Jacobian *before* applying the fundamental theorem of calculus.
There is no assumed distributional flux or unproved surface-divergence formula. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set
open scoped ENNReal Interval
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]
def unitRadialVector (x:H):H:=‖x‖⁻¹ • x

def newtonFluxRead (D:H→H→L[ℝ]ℝ) (x:H):ℝ:=
  (D x (unitRadialVector x))/‖x‖^(Module.finrank ℝ H-1)

theorem newton_flux_integrable (μ:Measure H) [μ.IsAddHaarMeasure] (D:H→H→L[ℝ]ℝ)
    (dc:Continuous D) {T:ℝ} : IntegrableOn (newtonFluxRead D) (closedBall (0:H) T) μ:=by
  let m:=Module.finrank ℝ H-1
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:H) (T+1)).exists_bound_of_continuousOn dc.continuousOn
  have hn:0<Module.finrank ℝ H:=Module.finrank_pos
  have hm:(m:ℝ)<(Module.finrank ℝ H:ℝ):=by exact_mod_cast (show m<Module.finrank ℝ H from Nat.sub_lt hn Nat.zero_lt_one)
  have read:Measurable (newtonFluxRead D):=by
    unfold newtonFluxRead unitRadialVector
    fun_prop (disch:=exact dc.measurable)
  have ctrl:∀ᵐx ∂μ.restrict (ball (0:H) (T+1)),‖newtonFluxRead D x‖≤C*‖x‖^(-(m:ℝ)):=by
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro x hx
    have unit:‖unitRadialVector x‖≤1:=by
      unfold unitRadialVector
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      by_cases h:x=0
      · simp [h]
      · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have b:‖D x (unitRadialVector x)‖≤C:=calc
      _ ≤ ‖D x‖*‖unitRadialVector x‖:=(D x).le_opNorm _
      _ ≤ ‖D x‖*1:=mul_le_mul_of_nonneg_left unit (norm_nonneg _)
      _ ≤ C:=by simpa only [mul_one] using hC x (ball_subset_closedBall hx)
    rw [newtonFluxRead,norm_div,Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _),
      Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  have v:=integrableOn_ball_of_norm_le_rpow hn hm ctrl read.aestronglyMeasurable
  exact v.mono_set (closedBall_subset_ball (by linarith))

theorem weak_unit_newton_charge (μ:Measure H) [μ.IsAddHaarMeasure] (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) {T:ℝ} (tp:0≤T)
    (outer:∀θ:sphere (0:H) 1,F (T • (θ:H))=0):
    (∫x in closedBall 0 T,newtonFluxRead D x ∂μ)=-(μ.toSphere.real univ)*F 0:=by
  rw [actual_ball_angular_read μ tp _ (newton_flux_integrable μ D dc)]
  have radial (θ:sphere (0:H) 1):
      (∫r in (0:ℝ)..T,r^(Module.finrank ℝ H-1)*newtonFluxRead D (r • (θ:H)))= -F 0:=by
    let j:=fun r:ℝ=>D (r • (θ:H)) (θ:H)
    have dj (r:ℝ):HasDerivAt (fun u:ℝ=>F (u • (θ:H))) (j r) r:=by
      apply (hd (r • (θ:H))).comp_hasDerivAt r
      simpa only [id_eq,one_smul] using (hasDerivAt_id r).smul_const (θ:H)
    have jc:Continuous j:=by unfold j;fun_prop
    have equ:(∫r in (0:ℝ)..T,r^(Module.finrank ℝ H-1)*newtonFluxRead D (r • (θ:H)))=∫r in (0:ℝ)..T,j r:=by
      rw [intervalIntegral.integral_of_le tp,intervalIntegral.integral_of_le tp]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have one:‖(θ:H)‖=1:=by simpa only [mem_sphere,dist_zero_right] using θ.property
      have nn:‖r • (θ:H)‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,one,mul_one]
      have id:unitRadialVector (r • (θ:H))=(θ:H):=by
        unfold unitRadialVector
        rw [nn,smul_smul,inv_mul_cancel₀ hr.1.ne',one_smul]
      change r^(Module.finrank ℝ H-1)*(D (r • (θ:H)) (unitRadialVector (r • (θ:H)))/‖r • (θ:H)‖^(Module.finrank ℝ H-1))=D (r • (θ:H)) (θ:H)
      rw [id,nn]
      field_simp [hr.1.ne']
    rw [equ,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>dj u) (jc.intervalIntegrable ..),
      outer θ,zero_smul,zero_sub]
  simp only [radial,integral_const,smul_eq_mul,mul_neg,neg_mul]

#print axioms newton_flux_integrable
#print axioms weak_unit_newton_charge
end KiwiLean.S0003
