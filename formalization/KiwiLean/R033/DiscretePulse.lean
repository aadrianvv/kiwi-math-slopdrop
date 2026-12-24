import KiwiLean.R033.BrownianPath
/-! Exact discrete-to-physical comparison on an entire Kac frequency
block. The pulse-weighted sum of the actual letters is the Stieltjes
integral of its step-function primitive; its discrepancy from the true
Brownian integral costs only the uniform primitive error, simultaneously
for every continuous log-time and both sign conventions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def atomStep (x z y:ℝ):ℝ:=if x<y then z else 0
theorem pulse_step_eq (c z t:ℝ):
    (fun y=>pulse t y*atomStep c z y)=(Ioi c).indicator (fun y=>pulse t y*z):=by
  funext y
  by_cases h:c<y <;> simp [atomStep,h,Set.mem_Ioi]

theorem pulse_step_integrable (a b c z t:ℝ):
    IntervalIntegrable (fun y=>pulse t y*atomStep c z y) volume a b:=by
  rw [pulse_step_eq,intervalIntegrable_iff]
  apply IntegrableOn.indicator
  · have CP:Continuous (fun y=>pulse t y*z):=by unfold pulse;fun_prop
    exact (CP.intervalIntegrable a b).def'
  · exact measurableSet_Ioi

theorem pulse_step_identity {a b c:ℝ} (ac:a≤c)(cb:c<b) (t z:ℝ):
    primitiveOutput a b t (atomStep c z)=pulse t c*z:=by
  have E:Ioi c ∩ Ioc a b=Ioc c b:=by
    ext y
    constructor
    · intro h;exact ⟨h.1,h.2.2⟩
    · intro h;exact ⟨h.1,ac.trans_lt h.1,h.2⟩
  have K:(∫y in a..b,pulse t y*atomStep c z y)=
      (∫y in c..b,pulse t y)*z:=by
    rw [pulse_step_eq,intervalIntegral.integral_of_le (ac.trans cb.le),MeasureTheory.integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,E,←intervalIntegral.integral_of_le cb.le,
        intervalIntegral.integral_mul_const]
  unfold primitiveOutput
  rw [K,show atomStep c z b=z by simp [atomStep,cb]]
  rw [←pulse_endpoint_balance c b t];ring

theorem discrete_block_primitive {ι:Type*} [Fintype ι] {a b:ℝ} (x u:ι→ℝ)
    (ac:∀i,a≤x i)(cb:∀i,x i<b)(t:ℝ):
    primitiveOutput a b t (fun y=>∑i,atomStep (x i) (u i) y)=∑i,pulse t (x i)*u i:=by
  simp only [primitiveOutput,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _=>pulse_step_integrable a b (x i) (u i) t),
    Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>pulse_step_identity (ac i) (cb i) t (u i)

theorem primitiveOutput_le_integrable {a b M:ℝ} (ab:a≤b) (t:ℝ)(W:ℝ→ℝ)
    (I:IntervalIntegrable (fun y=>pulse t y*W y) volume a b)
    (bound:∀y∈Icc a b,|W y|≤M):
    |primitiveOutput a b t W|≤pulse t a*M:=by
  have cp:Continuous (pulse t):=by unfold pulse;fun_prop
  have H:|∫y in a..b,pulse t y*W y|≤(∫y in a..b,pulse t y)*M:=by
    rw [←intervalIntegral.integral_mul_const]
    apply (intervalIntegral.abs_integral_le_integral_abs ab).trans
    apply intervalIntegral.integral_mono_on ab I.abs ((cp.mul continuous_const).intervalIntegrable a b)
    intro y hy
    change |pulse t y*W y|≤pulse t y*M
    rw [abs_mul,abs_of_nonneg (pulse_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (bound y hy) (pulse_nonneg _ _)
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (pulse_nonneg _ _),abs_of_pos (exp_pos _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (bound b ⟨ab,le_rfl⟩) (pulse_nonneg _ _))
    (mul_le_mul_of_nonneg_left H (exp_pos _).le)).trans_eq
  rw [←pulse_endpoint_balance a b t];ring

theorem discrete_brownian_pulse_gap (F:FBM (1/2)) {a b M:ℝ}(ab:a<b){ι:Type*}[Fintype ι]
    (x u:ι→ℝ)(ac:∀i,a≤x i)(cb:∀i,x i<b)(w:F.Ω)
    (bound:∀y∈Icc a b,|(∑i,atomStep (x i) (u i) y)-F.B (y-a) w|≤M)(t:ℝ):
    |(∑i,pulse t (x i)*u i)-brownianPulse F ab.le t w|≤pulse t a*M:=by
  let V:=fun y=>∑i,atomStep (x i) (u i) y
  let W:=fun y=>F.B (y-a) w
  have cp:Continuous (pulse t):=by unfold pulse;fun_prop
  have cw:Continuous W:=(F.paths w).comp (continuous_id.sub continuous_const)
  have I:IntervalIntegrable (fun y=>pulse t y*V y) volume a b:=by
    simp only [V,Finset.mul_sum]
    have eq:(fun y=>∑i,pulse t y*atomStep (x i) (u i) y)=(∑i, fun y=>pulse t y*atomStep (x i) (u i) y):=by
      funext y; simp
    rw [eq]
    exact IntervalIntegrable.sum Finset.univ (fun i _=>pulse_step_integrable a b (x i) (u i) t)
  have J:IntervalIntegrable (fun y=>pulse t y*W y) volume a b:=(cp.mul cw).intervalIntegrable _ _
  have K:IntervalIntegrable (fun y=>pulse t y*(V y-W y)) volume a b:=by
    simpa only [mul_sub] using I.sub J
  rw [←discrete_block_primitive x u ac cb t,brownianPulse_physical F ab]
  change |primitiveOutput a b t V-primitiveOutput a b t W|≤_
  have eq:primitiveOutput a b t V-primitiveOutput a b t W=primitiveOutput a b t (fun y=>V y-W y):=by
    simp only [primitiveOutput,mul_sub,intervalIntegral.integral_sub I J]
    ring
  rw [eq]
  exact primitiveOutput_le_integrable ab.le t _ K bound
#print axioms discrete_block_primitive
#print axioms discrete_brownian_pulse_gap
end KiwiLean.R033
