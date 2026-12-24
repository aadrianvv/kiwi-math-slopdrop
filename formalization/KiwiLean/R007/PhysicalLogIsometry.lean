import KiwiLean.R007.NoiseVariance
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-! Passage from the original x-variable of the Brownian comparison to log
coordinates. The Jacobian carries its square root, not its inverse. The
identity is first proved for arbitrary deterministic weights and then for
the literal min(1,k/x) weights from the partitions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real Filter
open scoped ENNReal RealInnerProductSpace
def logPull (f : ℝ → ℝ) (s : ℝ) := exp (s/2)*f (exp s)

theorem log_inner_change (T : ℝ) (f g : ℝ → ℝ) :
    (∫ y in Ioc 1 (exp T), f y*g y) =
      ∫ s in Ioc 0 T, logPull f s * logPull g s := by
  have K := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))
    (fun s _ => (hasDerivAt_exp s).hasDerivWithinAt) exp_injective.injOn (fun y => f y*g y)
  rw [image_exp_Ioc,exp_zero] at K
  refine K.trans (setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_))
  have hs : exp s = exp (s/2)*exp (s/2) := by rw [← exp_add];congr 1;ring
  rw [abs_of_pos (exp_pos s),smul_eq_mul]
  change rexp s * (f (rexp s)*g (rexp s)) = (rexp (s/2)*f (rexp s))*(rexp (s/2)*g (rexp s))
  calc
    _ = (exp (s/2)*exp (s/2))*(f (exp s)*g (exp s)) := by rw [← hs]
    _ = _ := by ring

/-- In terms of the standard white noise (W⁺−W⁻)/√2, the prefactor is
1/√(2k). Here k=exp t and sqrt(k)=exp(t/2). -/
def physicalWeight (t y : ℝ) := min 1 (exp t/y)/(sqrt 2*exp (t/2))

theorem physical_weight (t y : ℝ) :
    physicalWeight t y = min 1 (exp t/y)/(sqrt (2*exp t)) := by
  unfold physicalWeight
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  congr 1
  rw [show exp t = exp (t/2)^2 by rw [←exp_nat_mul];congr 1;push_cast;ring,
    Real.sqrt_sq (exp_pos _).le]

theorem pull_physicalWeight (t : ℝ) {s : ℝ} : logPull (physicalWeight t) s = cusp (s-t) := by
  unfold logPull physicalWeight cusp
  rcases le_total s t with h|h
  · rw [min_eq_left ((one_le_div (exp_pos s)).mpr (exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h),neg_neg,show (s-t)/2=s/2-t/2 by ring,exp_sub]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring
  · rw [min_eq_right ((div_le_one (exp_pos s)).mpr (exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h),show -(s-t)/2=t/2-s/2 by ring,exp_sub]
    have K (x : ℝ) : exp x=exp (x/2)^2 := by rw [←exp_nat_mul];congr 1;push_cast;ring
    conv_lhs => arg 2;arg 1;rw [K t,K s]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2),(exp_pos _).ne']

def physicalFun (T t : ℝ) := (Ioc 1 (exp T)).indicator (physicalWeight t)
theorem physical_mem (T t : ℝ) : MemLp (physicalFun T t) 2 (volume:Measure ℝ) := by
  have me : Measurable (physicalWeight t) := by unfold physicalWeight;fun_prop
  have co : ContinuousOn (physicalWeight t) (Icc 1 (exp T)) := by
    have v : ContinuousOn (fun y : ℝ => exp t / y) (Icc 1 (exp T)) :=
      continuousOn_const.div continuousOn_id (fun _ hx => (lt_of_lt_of_le zero_lt_one hx.1).ne')
    exact (ContinuousOn.inf (continuousOn_const (c:=(1:ℝ))) v).div_const _
  apply (memLp_two_iff_integrable_sq ((me.indicator measurableSet_Ioc).aestronglyMeasurable)).mpr
  have z : IntegrableOn (fun y => physicalWeight t y ^ 2) (Ioc 1 (exp T)) :=
    (co.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (z.integrable_indicator measurableSet_Ioc).congr (Eventually.of_forall fun y => ?_)
  by_cases h : y∈Ioc 1 (exp T) <;> simp [physicalFun,h]

def physicalLoad (T t : ℝ) : Driving := (physical_mem T t).toLp _
theorem physicalLoad_ae (T t : ℝ) : ⇑(physicalLoad T t)=ᵐ[volume] physicalFun T t := MemLp.coeFn_toLp _

theorem physical_log_gram (T s t : ℝ) :
    ⟪physicalLoad T s,physicalLoad T t⟫=⟪interior T s,interior T t⟫ := by
  have L : ⟪physicalLoad T s,physicalLoad T t⟫ = ∫ y in Ioc 1 (exp T), physicalWeight s y*physicalWeight t y := by
    rw [L2.inner_def,←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [physicalLoad_ae T s,physicalLoad_ae T t] with y A B
    rw [A,B,Real.inner_apply]
    by_cases h : y∈Ioc 1 (exp T)
    · simp [physicalFun,h,mul_comm]
    · simp [physicalFun,h]
  rw [L,log_inner_change,interior,interior,restricted_inner]
  exact setIntegral_congr_fun measurableSet_Ioc (fun u _ => congrArg₂ (·*·)
    (pull_physicalWeight s) (pull_physicalWeight t))
#print axioms log_inner_change
#print axioms pull_physicalWeight
#print axioms physical_log_gram
end KiwiLean.R007.Gaussian
