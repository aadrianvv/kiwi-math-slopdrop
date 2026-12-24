import KiwiLean.R007.EarlyWingCoupling
import KiwiLean.R007.ExponentialMoments
import KiwiLean.R033.CltVectorPrice
/-! An early cut must use a coupling independent of the ambient
integer n: construct the exponential and Gaussian increments once,
then on this one space obtain every temperature-rounded true wing. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R033
open scoped ENNReal

def shiftedExp:Measure ℝ:=unitExp.map (fun t:ℝ=>t-1)
instance:IsProbabilityMeasure shiftedExp:=by unfold shiftedExp;infer_instance
theorem center_exp_preserving:MeasurePreserving (fun t:ℝ=>t-1) unitExp shiftedExp:=⟨by fun_prop,rfl⟩
theorem shifted_exp_moments:MemLp (fun t:ℝ=>t) 4 shiftedExp ∧
    (∫t,t ∂shiftedExp)=0 ∧ (∫t,t^2 ∂shiftedExp)=1 := by
  let f:=fun t:ℝ=>t-1
  have E:(∫x:ℝ,x ∂unitExp)=1:=by simpa using unitExp_pow_moment 1
  have X:MemLp (fun t:ℝ=>t) 4 unitExp:=by
    apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
    have H:Integrable (fun t:ℝ=>t^4) unitExp:=Integrable.of_integral_ne_zero (by rw [unitExp_pow_moment];norm_num)
    simpa [Real.norm_eq_abs,(show Even (4:ℕ) by decide).pow_abs] using H
  have X0:(∫t,f t ∂unitExp)=0:=by
    dsimp [f]
    rw [integral_sub (unitExp_L2.integrable (by norm_num)) (integrable_const _),E]
    simp
  have B:MemLp f 4 unitExp:=X.sub (memLp_const (1:ℝ))
  have V:=unitExp_variance
  rw [variance_eq_integral (by fun_prop),E] at V
  have h:=center_exp_preserving.hasLaw
  exact ⟨(memLp_map_measure_iff aestronglyMeasurable_id center_exp_preserving.measurable.aemeasurable).mpr B,
    h.integral_eq.symm.trans X0,((h.integral_comp (f:=fun t:ℝ=>t^2) (by fun_prop)).symm).trans V⟩

def expFourthBase:ℝ:=∫t,t^4 ∂shiftedExp
def expThirdBase:ℝ:=(∫t,|t|^3 ∂shiftedExp)+(∫t,|t|^3 ∂gaussianReal 0 1)
def expPrice:ℝ:=1+9*(expFourthBase+3+(∫t,t^4 ∂gaussianReal 0 1))+6*((4/3)*expThirdBase+3)

theorem one_early_chunk (n k:ℕ) (np:0<n) (kp:0<k) (size:k^96≤n):
    ∃Q:Measure ((ℝ×(Fin n→ℝ))×(Fin n→ℝ)),IsProbabilityMeasure Q ∧
      MeasurePreserving (fun z:((ℝ×(Fin n→ℝ))×(Fin n→ℝ))=>z.1.2) Q (expNoise n) ∧
      MeasurePreserving Prod.snd Q (Measure.pi fun _:Fin n=>gaussianReal 0 1) ∧
      (∫z,(markedStat n (fun t:ℝ=>t-1) z.1.2-groupStatistic n z.2)^2 ∂Q)≤expPrice/(k:ℝ)^2 ∧
      ∀(h:Fin n→ℝ)(hp:∀i,0<h i),
        MeasurePreserving (fun z i=>rounded (h i) (z.1.2 i)) Q (blockLaw (fun i=>expSuccess (h i) (hp i))) := by
  have k1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k from kp)
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n from np)
  have nn:(k:ℝ)^48≤sqrt (n:ℝ):=by
    apply Real.le_sqrt_of_sq_le
    rw [show ((k:ℝ)^48)^2=(k:ℝ)^96 by ring]
    exact_mod_cast size
  have c0:0≤expThirdBase:=add_nonneg (integral_nonneg (fun _=>by positivity)) (integral_nonneg (fun _=>by positivity))
  have t:expThirdBase≤expThirdBase*(k:ℝ)^24:=le_mul_of_one_le_right c0 (one_le_pow₀ k1)
  have f:expFourthBase≤expFourthBase*(n:ℝ):=le_mul_of_one_le_right (integral_nonneg fun _=>by positivity) n1
  obtain ⟨Q,hQ,hx,hy,b⟩:=original_vector_dyadic_coupling unitExp shiftedExp _ center_exp_preserving
    np kp shifted_exp_moments.1 shifted_exp_moments.2.1 shifted_exp_moments.2.2 c0 nn t f
  refine ⟨Q,hQ,hx,hy,b,?_⟩
  intro h hp
  have hr:MeasurePreserving (fun x:Fin n→ℝ=>fun i=>rounded (h i) (x i)) (expNoise n)
      (blockLaw (fun i=>expSuccess (h i) (hp i))):=⟨by fun_prop,joint_rounded_law h hp⟩
  exact hr.comp hx
#print axioms one_early_chunk
end KiwiLean.R007.BlockFourier
