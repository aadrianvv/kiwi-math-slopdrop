import KiwiLean.R404.Dec23GPSCloudStratum
import KiwiLean.R404.Dec23GPSPoissonVoid
import KiwiLean.R404.Dec23GPSUniformMarks
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Marking the actual finite unmarked pivotal measure by an independent
tag (in particular, a uniform physical clock). Joint weak convergence of
unmarked finite measures implies weak convergence of the marked intensities,
including at zero. Fixed clock times are almost surely not sampled by the
actual Poisson cloud, even when its spatial intensity is atomic. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical
namespace KiwiLean.R404.GPSPoisson
variable {X Y:Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

def withTags (ν:ProbabilityMeasure Y) (m:FiniteMeasure X):FiniteMeasure (X×Y):=m.prod ν.toFiniteMeasure

theorem tag_test (ν:ProbabilityMeasure Y) (H:X×Y→ᵇℝ) :
    ∃A:X→ᵇℝ,∀m:FiniteMeasure X,(∫z,H z ∂(withTags ν m:Measure (X×Y)))=∫x,A x ∂(m:Measure X):=by
  let K (x:X):ProbabilityMeasure (X×Y):=(diracProba x).prod ν
  let f (x:X):ℝ:=∫v,H v ∂(K x:Measure (X×Y))
  have cp:Continuous K:=ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk continuous_const)
  have cf:Continuous f:=by
    apply continuous_iff_continuousAt.mpr;intro x
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (cp.tendsto x) H
  have bf (x:X):‖f x‖≤‖H‖:=by
    simpa only [f,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ:=(K x:Measure (X×Y))) (Eventually.of_forall H.norm_coe_le_norm)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f cf ‖H‖ bf,fun m=>?_⟩
  have integrable:Integrable (fun z:X×Y=>H z) ((m:Measure X).prod (ν:Measure Y)) := H.integrable (μ:=(m:Measure X).prod (ν:Measure Y))
  change (∫z,H z ∂(m:Measure X).prod (ν:Measure Y))=∫x,f x ∂(m:Measure X)
  rw [integral_prod (fun z=>H z) integrable]
  apply integral_congr_ae (Eventually.of_forall (fun x=>?_))
  change _=∫v,H v ∂(Measure.dirac x).prod (ν:Measure Y)
  rw [Measure.dirac_prod,integral_map measurable_prodMk_left.aemeasurable H.continuous.aestronglyMeasurable]

theorem continuous_withTags (ν:ProbabilityMeasure Y):Continuous (withTags (X:=X) ν):=by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro H
  obtain ⟨A,eq⟩:=tag_test ν H
  simp_rw [eq]
  exact FiniteMeasure.continuous_integral_boundedContinuousFunction A

variable [Nonempty X] [Nonempty Y]
omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [BorelSpace Y] in
theorem tag_avoids_null (m:FiniteMeasure X) (ν:ProbabilityMeasure Y) {A:Set Y}
    (ma:MeasurableSet A) (nul:(ν:Measure Y) A=0):
    ∀ᵐ c ∂actualCloud (withTags ν m),∀j<c.1,(c.2 j).2∉A :=by
  let E:Set (X×Y):=univ ×ˢ A
  have me:MeasurableSet E:=MeasurableSet.univ.prod ma
  have mass:(withTags ν m:Measure (X×Y)).real E=0:=by
    change ((m:Measure X).prod (ν:Measure Y)).real (univ ×ˢ A)=0
    rw [measureReal_prod_prod,measureReal_def (μ:=(ν:Measure Y)),nul,ENNReal.toReal_zero,mul_zero]
  have h:=actual_void (withTags ν m) E me
  rw [mass,neg_zero,Real.exp_zero] at h
  have mem:avoids E∈ae (actualCloud (withTags ν m)):=by
    apply (mem_ae_iff_prob_eq_one (measurable_avoids E me)).mpr
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp (h.trans ENNReal.toReal_one.symm)
  filter_upwards [mem] with c hc j hj hjA
  exact hc j hj ⟨mem_univ _,hjA⟩

/-- All finitely many moving evaluation times read the very same arrived
marks as the limiting times as soon as no sampled coordinate sits at a test
time. This does not claim uniform convergence of the jump times. -/
theorem finite_time_bits {I J L:Type*} [Finite I] [Finite J] {l:Filter L}
    {clock:L→I→ℝ} {point:I→ℝ} (t:J→ℝ) (s:L→J→ℝ)
    (cm:∀i,Tendsto (fun n=>clock n i) l (𝓝 (point i))) (tm:∀j,Tendsto (fun n=>s n j) l (𝓝 (t j)))
    (apart:∀i j,point i≠t j):
    ∀ᶠ n in l,∀i j,clock n i≤s n j ↔ point i≤t j:=by
  apply Filter.eventually_all.mpr;intro i;apply Filter.eventually_all.mpr;intro j
  rcases (apart i j).lt_or_gt with lo|hi
  · filter_upwards [(cm i).eventually_lt (tm j) lo] with n hn;exact iff_of_true hn.le lo.le
  · filter_upwards [(tm j).eventually_lt (cm i) hi] with n hn;exact iff_of_false hn.not_ge hi.not_ge

#print axioms continuous_withTags
#print axioms tag_avoids_null
#print axioms finite_time_bits
end KiwiLean.R404.GPSPoisson
