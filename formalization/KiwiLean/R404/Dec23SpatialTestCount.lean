import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularArmCoreBounds
/-! Site-averaged occupation of a genuine Bernoulli event. Uniform
integrability for any arm-dominated test, not just a finite-size band. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology Classical BigOperators

def spatialBandCount (A:Finset Site) (E:Set Config) (ω:Config):ℝ:=
  ∑ x∈A,(shiftConfig x ⁻¹' E).indicator (fun _=>(1:ℝ)) ω

theorem spatialBandCount_nonneg (A:Finset Site) (E:Set Config) (ω:Config):0≤spatialBandCount A E ω:=
  Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _

theorem spatialBandCount_le_card (A:Finset Site) (E:Set Config) (ω:Config):spatialBandCount A E ω≤A.card:=by
  calc _ ≤ ∑ _x∈A,(1:ℝ):=by
             apply Finset.sum_le_sum
             intro x _
             by_cases h:ω∈shiftConfig x ⁻¹' E <;> simp [h]
       _ = _:=by simp

theorem measurable_spatialBandCount (A:Finset Site) {E:Set Config} (hE:MeasurableSet E):
    Measurable (spatialBandCount A E):=
  Finset.measurable_sum _ fun x _=>measurable_const.indicator ((measurePreserving_shiftConfig ⟨0,le_rfl,zero_le_one⟩ x).measurable hE)

theorem spatialBandCount_mean (p:Icc (0:ℝ) 1) (A:Finset Site) {E:Set Config} (hE:MeasurableSet E):
    (∫ω,spatialBandCount A E ω ∂siteLaw p)=(A.card:ℝ)*(siteLaw p).real E:=by
  unfold spatialBandCount
  rw [integral_finsetSum _ (fun x _=>(integrable_const _).indicator ((measurePreserving_shiftConfig p x).measurable hE))]
  calc _ = ∑ _x∈A,(siteLaw p).real E:=by
            apply Finset.sum_congr rfl
            intro x _
            exact (integral_indicator_one (μ:=siteLaw p) ((measurePreserving_shiftConfig p x).measurable hE)).trans
                ((measurePreserving_shiftConfig p x).measureReal_preimage hE.nullMeasurableSet)
       _ = _:=by simp

theorem bounded_spatial_sq_integrable (p:Icc (0:ℝ) 1) (A:Finset Site) (X:Config→ℝ) (hm:Measurable X)
    (lo:∀ω,0≤X ω) (hi:∀ω,X ω≤(A.card:ℝ)):Integrable (fun ω=>X ω^2) (siteLaw p):=by
  apply (integrable_const ((A.card:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (lo ω) (hi ω) 2

theorem spatialCount_dom_of_arm_subset (A:Finset Site) {E:Set Config} {L:ℕ} (h:E⊆fullPlaneArm 0 L) (ω:Config):
    spatialBandCount A E ω≤(fullPlaneArmCount A L ω:ℝ):=by
  rw [fullPlaneArmCount_cast_eq_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases q:ω∈shiftConfig x ⁻¹' E
  · have H:ω∈fullPlaneArm x L:=by rw [fullPlaneArm_eq_preimage_shift];exact h q
    simp [q,H]
  · simp only [Set.indicator_of_notMem q]
    exact Set.indicator_nonneg (fun _ _=>zero_le_one) _

def cellAverage (a:ℝ) (A:Finset Site) (E:Set Config) (ω:Config):ℝ:=
  (a/(A.card:ℝ))*spatialBandCount A E ω

theorem cellAverage_integral (p:Icc (0:ℝ) 1) (a:ℝ) (A:Finset Site) (pos:0<A.card) {E:Set Config} (me:MeasurableSet E):
    (∫ω,cellAverage a A E ω ∂siteLaw p)=a*(siteLaw p).real E:=by
  unfold cellAverage
  rw [integral_const_mul,spatialBandCount_mean _ _ me]
  field_simp [(Nat.cast_pos.mpr pos:0<(A.card:ℝ)).ne']

theorem cellAverage_measurable (a:ℝ) (A:Finset Site) {E:Set Config} (me:MeasurableSet E):
    Measurable (cellAverage a A E):=measurable_const.mul (measurable_spatialBandCount A me)

theorem cellAverage_nonneg {a:ℝ} (a0:0≤a) (A:Finset Site) (E:Set Config) (ω:Config):0≤cellAverage a A E ω:=
  mul_nonneg (div_nonneg a0 (Nat.cast_nonneg _)) (spatialBandCount_nonneg _ _ _)

theorem cellAverage_integrable_sq (p:Icc (0:ℝ) 1) {a:ℝ} (a0:0≤a) (A:Finset Site) {E:Set Config} (me:MeasurableSet E):
    Integrable (fun ω=>(cellAverage a A E ω)^2) (siteLaw p):=by
  have C0:0≤a/(A.card:ℝ):=div_nonneg a0 (Nat.cast_nonneg _)
  have bd (ω:Config):cellAverage a A E ω≤(a/(A.card:ℝ))*(A.card:ℝ):=
    mul_le_mul_of_nonneg_left (spatialBandCount_le_card _ _ _) C0
  apply (integrable_const (((a/(A.card:ℝ))*(A.card:ℝ))^2)).mono' ((cellAverage_measurable a A me).pow_const 2).aestronglyMeasurable
  exact ae_of_all _ fun ω=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (cellAverage_nonneg a0 A E ω) (bd ω) 2

theorem cellAverage_arm_second (p:Icc (0:ℝ) 1) (center:Site) {K:ℝ} (K0:0≤K) {a C:ℝ} (a0:0≤a)
    {t:ℕ} (tp:0<t) {E:Set Config} (me:MeasurableSet E) (arm:E⊆fullPlaneArm 0 (3*t))
    (rate:a/(reservoirCore center t).card*(t:ℝ)^volumeExponent≤C)
    (arms:∀x:Site,∀L:ℕ,0<L→L≤3*t→(siteLaw p).real (fullPlaneArm x L)≤K*(L:ℝ)^(-armExponent)):
    (∫ω,(cellAverage a (reservoirCore center t) E ω)^2 ∂siteLaw p)≤coreSecondConstant K*C^2:=by
  let A:=reservoirCore center t
  let c:=a/(A.card:ℝ)
  let X:=spatialBandCount A E
  let Y:=fun ω=>(fullPlaneArmCount A (3*t) ω:ℝ)
  have c0:0≤c:=div_nonneg a0 (Nat.cast_nonneg _)
  have IX:=bounded_spatial_sq_integrable p A X (measurable_spatialBandCount A me) (spatialBandCount_nonneg A E) (spatialBandCount_le_card A E)
  have IY:=bounded_spatial_sq_integrable p A Y (measurable_fullPlaneArmCount_real A (3*t)) (fun _=>Nat.cast_nonneg _)
     (fun ω=>by dsimp only [Y,fullPlaneArmCount];exact_mod_cast Finset.card_filter_le _ _)
  have comp: (∫ω,X ω^2 ∂siteLaw p)≤coreSecondConstant K*((t:ℝ)^volumeExponent)^2:=
    (integral_mono IX IY (fun ω=>pow_le_pow_left₀ (spatialBandCount_nonneg A E ω) (spatialCount_dom_of_arm_subset A arm ω) 2)).trans
      (integral_reservoirCore_armCount_sq_upper p center tp K0 arms)
  change (∫ω,(c*X ω)^2 ∂siteLaw p)≤_
  simp_rw [mul_pow]
  rw [integral_const_mul]
  calc _ ≤ c^2*(coreSecondConstant K*((t:ℝ)^volumeExponent)^2):=mul_le_mul_of_nonneg_left comp (sq_nonneg _)
       _ = coreSecondConstant K*(c*(t:ℝ)^volumeExponent)^2:=by ring
       _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg c0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)) rate 2) (coreSecondConstant_pos K).le

#print axioms cellAverage_integral
#print axioms cellAverage_arm_second
end KiwiLean.R404.Triangular.RecordCross
end
