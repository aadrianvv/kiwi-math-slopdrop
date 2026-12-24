import KiwiLean.R033.MaximalTruncation
/-! Honest variance restoration after winsorization: a standardized
clipped coefficient is still a function of its *original* sample.
Only the original second moment and the truncated-away energy enter. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal ProbabilityTheory
def clipValue (A x:ℝ):ℝ:=if |x|≤A then x else 0
theorem clipValue_meas (A:ℝ):Measurable (clipValue A):=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id measurable_const
theorem clipValue_le (A x:ℝ):|clipValue A x|≤|x|:=by unfold clipValue;split <;>simp
theorem clipValue_cap {A:ℝ} (h:0≤A) (x:ℝ):|clipValue A x|≤A:=by unfold clipValue;split <;>simp_all
theorem clip_partition (A x:ℝ):clipValue A x+tailValue A x=x ∧ clipValue A x^2+tailValue A x^2=x^2:=by
  by_cases h:|x|≤A <;>simp [clipValue,tailValue,h]

theorem clip_variance_control {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    (X:Ω→ℝ) (H:MemLp X 2 μ) (H0:μ[X]=0) (H2:(∫w,X w^2 ∂μ)=1) (A:ℝ):
    let B:=fun w=>clipValue A (X w)
    let T:=fun w=>tailValue A (X w)
    let τ:=∫w,T w^2 ∂μ
    μ[T]= -μ[B] ∧ (μ[B])^2≤τ ∧ 1-2*τ≤Var[B;μ] ∧ Var[B;μ]≤1:=by
  dsimp only
  let B:=fun w=>clipValue A (X w)
  let T:=fun w=>tailValue A (X w)
  have HB:MemLp B 2 μ:=H.norm.mono' ((clipValue_meas A).comp_aemeasurable H.aemeasurable).aestronglyMeasurable
    (ae_of_all _ (fun w=>clipValue_le A (X w)))
  have HT:MemLp T 2 μ:=H.norm.mono' ((tailValue_meas A).comp_aemeasurable H.aemeasurable).aestronglyMeasurable
    (ae_of_all _ (fun w=>tailValue_le A (X w)))
  have comb:(∫w,B w+T w ∂μ)=μ[X]:=integral_congr_ae (ae_of_all _ fun w=>(clip_partition A (X w)).1)
  have energy:(∫w,(B w)^2+(T w)^2 ∂μ)=1:=
    (integral_congr_ae (ae_of_all _ fun w=>(clip_partition A (X w)).2)).trans H2
  rw [integral_add (HB.integrable (by norm_num)) (HT.integrable (by norm_num)),H0] at comb
  rw [integral_add HB.integrable_sq HT.integrable_sq] at energy
  have t0:0≤∫w,T w^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have mt:μ[T]= -μ[B]:=by linarith only [comb]
  have tm:=variance_nonneg T μ
  rw [variance_eq_sub HT,mt] at tm
  change 0≤(∫w,T w^2 ∂μ)-(-μ[B])^2 at tm
  have loss:μ[B]^2 ≤∫w,T w^2 ∂μ:=by nlinarith only [tm]
  change μ[T]= -μ[B] ∧ μ[B]^2≤_ ∧ _≤Var[B;μ] ∧ Var[B;μ]≤1
  rw [variance_eq_sub HB]
  change μ[T]= -μ[B] ∧ μ[B]^2≤(∫w,T w^2 ∂μ) ∧
    1-2*(∫w,T w^2 ∂μ)≤(∫w,B w^2 ∂μ)-μ[B]^2 ∧ (∫w,B w^2 ∂μ)-μ[B]^2≤1
  refine ⟨mt,loss,?_,?_⟩ <;>linarith only [energy,loss,t0,sq_nonneg μ[B]]
#print axioms clip_variance_control
end KiwiLean.R033
