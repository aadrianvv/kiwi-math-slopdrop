import KiwiLean.R007.DurfeeShapeHalves
import KiwiLean.R007.DurfeeGridIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
/-! Absolute (not merely relative) local central limit theorem for the true
untruncated Durfee-side atom. The normalizer is obtained by integrating the
step functions on the original integer mesh; no limit is hypothesized. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal

def majorant (x:ℝ):ℝ:=exp 1*exp (-(x^2)/4)
theorem integral_majorant:Integrable majorant:=by
  have H:Integrable (fun x:ℝ=>exp 1*exp (-(1/4:ℝ)*x^2)):=
    (integrable_exp_neg_mul_sq (show 0<(1/4:ℝ) by norm_num)).const_mul _
  convert H using 1;funext x;unfold majorant;congr 2;ring

theorem meas_right (M:ℝ) (P:0<M):Measurable (rightScaled M P):=by
  let q:=expTilt M P;let m:=sideMode q
  exact (measurable_of_countable (fun j:ℕ=>sideWeight q (m+j)/sideWeight q m)).comp
    ((measurable_id.mul_const (sqrt M)).nat_floor)
theorem meas_left (M:ℝ) (P:0<M):Measurable (leftScaled M P):=by
  let q:=expTilt M P;let m:=sideMode q
  exact (measurable_of_countable (fun j:ℕ=>if j+1≤m then sideWeight q (m-(j+1))/sideWeight q m else 0)).comp
    ((measurable_id.mul_const (sqrt M)).nat_floor)

theorem half_integrals (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop):
    Tendsto (fun n=>∫x in Ici (0:ℝ),rightScaled (M n) (P n) x) atTop (𝓝 (sqrt (Real.pi/2)/2)) ∧
    Tendsto (fun n=>∫x in Ici (0:ℝ),leftScaled (M n) (P n) x) atTop (𝓝 (sqrt (Real.pi/2)/2)) := by
  let ν:Measure ℝ:=volume.restrict (Ici 0)
  have ae:∀ᵐx ∂ν,0≤x:=ae_restrict_mem measurableSet_Ici
  have H:(∫x,exp (-2*x^2) ∂ν)=sqrt (Real.pi/2)/2:=by
    change (∫x in Ici (0:ℝ),exp (-2*x^2))=_
    rw [integral_Ici_eq_integral_Ioi];exact integral_gaussian_Ioi 2
  rw [←H]
  constructor
  · apply tendsto_integral_filter_of_dominated_convergence majorant
    · exact .of_forall fun n=>(meas_right _ (P n)).aestronglyMeasurable
    · filter_upwards [large.eventually_ge_atTop 1] with n hn
      filter_upwards [ae] with x hx
      obtain ⟨L,U⟩:=right_dom (P n) hn hx
      simpa only [Real.norm_eq_abs,abs_of_nonneg L,majorant] using U
    · exact integral_majorant.integrableOn
    · exact ae.mono fun _ hx=>(normalized_side_halves M P large hx).1
  · apply tendsto_integral_filter_of_dominated_convergence majorant
    · exact .of_forall fun n=>(meas_left _ (P n)).aestronglyMeasurable
    · filter_upwards [large.eventually_ge_atTop 1] with n hn
      filter_upwards [ae] with x hx
      obtain ⟨L,U⟩:=left_dom (P n) hn hx
      simpa only [Real.norm_eq_abs,abs_of_nonneg L,majorant] using U
    · exact integral_majorant.integrableOn
    · exact ae.mono fun _ hx=>(normalized_side_halves M P large hx).2

theorem finite_side_normalization (M:ℝ) (p:0<M) (h:1≤M):
    (∫x in Ici (0:ℝ),rightScaled M p x)+(∫x in Ici (0:ℝ),leftScaled M p x)=
    (normalizer (expTilt M p)/sideWeight (expTilt M p) (sideMode (expTilt M p)))/sqrt M := by
  let q:=expTilt M p;let m:=sideMode q;let s:=sqrt M
  let ν:Measure ℝ:=volume.restrict (Ici 0)
  have sp:0<s:=Real.sqrt_pos.mpr p
  have ae:∀ᵐx ∂ν,0≤x:=ae_restrict_mem measurableSet_Ici
  have IR:Integrable (rightScaled M p) ν:=integral_majorant.integrableOn.mono' (meas_right _ p).aestronglyMeasurable
    (ae.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (right_dom p h hx).1];exact (right_dom p h hx).2)
  have IL:Integrable (leftScaled M p) ν:=integral_majorant.integrableOn.mono' (meas_left _ p).aestronglyMeasurable
    (ae.mono fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (left_dom p h hx).1];exact (left_dom p h hx).2)
  have A:=exact_grid_integral sp (fun j=>sideWeight q (m+j)/sideWeight q m) IR
  have B:=exact_grid_integral sp (fun j=>if j<m then sideWeight q (m-(j+1))/sideWeight q m else 0) IL
  exact ((congrArg₂ (·+·) A B).trans (add_div _ _ _).symm).trans (congrArg (·/s) (mode_split_sum q))

theorem durfee_modal_local_limit (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop):
    Tendsto (fun n=>sqrt (M n)*(sideLaw (expTilt (M n) (P n))).real {sideMode (expTilt (M n) (P n))})
      atTop (𝓝 (1/sqrt (Real.pi/2))) := by
  let q n:=expTilt (M n) (P n);let s n:=sqrt (M n);let m n:=sideMode (q n)
  obtain ⟨R,L⟩:=half_integrals M P large
  have G:Tendsto (fun n=>(normalizer (q n)/sideWeight (q n) (m n))/s n) atTop (𝓝 (sqrt (Real.pi/2))):=by
    have H:=R.add L
    rw [show sqrt (Real.pi/2)/2+sqrt (Real.pi/2)/2=sqrt (Real.pi/2) by ring] at H
    exact H.congr' ((large.eventually_ge_atTop 1).mono fun n hn=>finite_side_normalization _ (P n) hn)
  have H:Tendsto (fun n=>1/((normalizer (q n)/sideWeight (q n) (m n))/s n)) atTop (𝓝 (1/sqrt (Real.pi/2))):=
    tendsto_const_nhds.div G (ne_of_gt (show 0<sqrt (Real.pi/2) by positivity))
  apply H.congr';filter_upwards with n
  rw [sideLaw_atom]
  change 1/(normalizer (q n)/sideWeight (q n) (m n)/s n)=s n*(sideWeight (q n) (m n)/normalizer (q n))
  have sp:0<s n:=Real.sqrt_pos.mpr (P n)
  field_simp [(normalizer_pos (q n)).ne',(sideWeight_pos (q n) (m n)).ne',sp.ne']

/-- The actual local Gaussian atom, including the normalization constant,
at every square-root-scaled side, not just at the maximal one. -/
theorem durfee_local_gaussian (M:ℕ→ℝ) (P:∀n,0<M n) (large:Tendsto M atTop atTop)
    (u:ℕ→ℕ) {x:ℝ} (hu:Tendsto (fun n=>loc (M n) (u n)) atTop (𝓝 x)):
    Tendsto (fun n=>sqrt (M n)*(sideLaw (expTilt (M n) (P n))).real {u n})
      atTop (𝓝 (exp (-2*x^2)/sqrt (Real.pi/2))) := by
  let q n:=expTilt (M n) (P n)
  let m n:=sideMode (q n)
  have st:=Real.tendsto_sqrt_atTop.comp large
  have inv:Tendsto (fun n=>1/sqrt (M n)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop st
  have mc:Tendsto (fun n=>loc (M n) (m n)) atTop (𝓝 0):=by
    apply tends_of_error inv;filter_upwards with n
    change |((m n:ℝ)-M n*b)/sqrt (M n)-0|≤1/sqrt (M n)
    rw [sub_zero,abs_div,abs_of_pos (Real.sqrt_pos.mpr (P n))]
    exact div_le_div_of_nonneg_right (durfee_mode_location _ (P n)).le (Real.sqrt_nonneg _)
  have result:=(side_relative_gaussian M P large u m hu mc).mul (durfee_modal_local_limit M P large)
  rw [zero_pow (by decide : 2≠0),sub_zero,mul_one_div] at result
  apply result.congr';filter_upwards with n
  let μ:=sideLaw (q n)
  change μ.real {u n}/μ.real {m n}*(sqrt (M n)*μ.real {m n})=sqrt (M n)*μ.real {u n}
  have nz:μ.real {m n}≠0:=by
    change (sideLaw (q n)).real {m n}≠0;rw [sideLaw_atom];exact (div_pos (sideWeight_pos _ _) (normalizer_pos _)).ne'
  field_simp [nz]

#print axioms durfee_local_gaussian
#print axioms durfee_modal_local_limit
end KiwiLean.R007.SideCLT
