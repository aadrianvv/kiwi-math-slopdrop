import KiwiLean.R404.Dec23GPSPhysicalSpaceTime
import KiwiLean.R404.Dec23GPSAtomicPivotalMean
import KiwiLean.R404.Dec23GPSScaledMeasureLaplace

/-! The cutoff driving marks of the actual triangular process are Cox-Poisson
in the vanishing-rate limit. The only weak-limit input is the ordinary
(uncolored, unmarked) random *measure*, not any mark law, weighted intensity,
moment bound, or joint color/activation input. Dummy attempted updates on
a site of the wrong initial color have no effect on the physical process. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

def deficit (φ : Z →ᵇ ℝ) (nn : ∀ z,0≤φ z) : Z →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => 1-Real.exp (-φ z))
    (continuous_const.sub φ.continuous.neg.rexp) 1 (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn z))))]
      exact sub_le_self _ (Real.exp_pos _).le)

def pulse (A : Site → Set Config) (q : Bias) (z : Site → Z) (φ : Z →ᵇ ℝ)
    (w : Config) (i : Site) (u : Bias) : ℝ :=
  (A i).indicator (fun _ => (Iic q).indicator (fun _ => φ (z i)) u) w

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem pulse_measurable (A : Site → Set Config) (mA : ∀ i, MeasurableSet (A i))
    (q : Bias) (z : Site → Z) (φ : Z →ᵇ ℝ) : measurableStimulus (pulse A q z φ) := by
  intro i
  classical
  have E : (fun p : Config × Bias => pulse A q z φ p.1 i p.2) =
      (Prod.fst ⁻¹' A i).indicator (fun p => (Iic q).indicator (fun _ => φ (z i)) p.2) := by
    funext p
    by_cases h : p.1 ∈ A i <;> simp [pulse,h]
  rw [E]
  exact ((measurable_const.indicator measurableSet_Iic).comp measurable_snd).indicator ((mA i).preimage measurable_fst)

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem pulse_singleMass (A : Site → Set Config) (q : Bias) (z : Site → Z) (φ : Z →ᵇ ℝ)
    (nn : ∀ z,0≤φ z) (w : Config) (i : Site) :
    singleMass (pulse A q z φ w i) = q.val * (A i).indicator (fun _ => deficit φ nn (z i)) w := by
  classical
  by_cases h : w∈A i
  · rw [indicator_of_mem h]
    unfold singleMass
    have H (u : Bias) : 1-Real.exp (-(pulse A q z φ w i u)) =
        (Iic q).indicator (fun _ => deficit φ nn (z i)) u := by
      by_cases hu : u≤q
      · simp only [pulse,indicator_of_mem h,indicator_of_mem (show u∈Iic q from hu)]; rfl
      · simp [pulse,h,show u∉Iic q from hu]
    simp_rw [H]
    rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,measureReal_def,unitInterval.volume_Iic,
      ENNReal.toReal_ofReal q.property.1]
  · simp [singleMass,pulse,h]

theorem pulse_mass (A : Site → Set Config) (S : Finset Site) (r : ℝ≥0) (rp : 0<r)
    (q : Bias) (z : Site → Z) (φ : Z →ᵇ ℝ) (nn : ∀ z,0≤φ z) (w : Config) :
    spaceTimeMass S (pulse A q z φ w) =
      (q.val/r.val) * GPSBump.evaluate (deficit φ nn) (GPSBump.pivots S r z A w) := by
  rw [GPSBump.evaluate_pivots,spaceTimeMass]
  simp_rw [pulse_singleMass A q z φ nn w]
  rw [← Finset.mul_sum]
  have cancel (a v k : ℝ) (nz : a≠0) : v*k = v/a*(a*k) := by field_simp
  exact cancel (r:ℝ) q.val _ (NNReal.coe_ne_zero.mpr rp.ne')

variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

def criticalFieldLaw : ProbabilityMeasure Config := ⟨siteLaw half,inferInstance⟩

theorem physical_pivotal_driver (S : ℕ → Finset Site) (r : ℕ → ℝ≥0)
    (rp : ∀ n, 0<r n) (r0 : Tendsto (fun n => (r n).val) atTop (𝓝 0)) {T : ℝ} (hT : 0≤T)
    (z : ℕ → Site → Z) (A : ℕ → Site → Set Config) (mA : ∀ n i, MeasurableSet (A n i))
    (ν : ProbabilityMeasure (FiniteMeasure Z)) (weak : Tendsto (fun n =>
      criticalFieldLaw.map (GPSBump.pivots (S n) (r n) (z n) (A n))) atTop (𝓝 ν))
    (φ : Z →ᵇ ℝ) (nn : ∀ z,0≤φ z) :
    Tendsto (fun n => markedSpaceTime (S n)
      (pulse (A n) (activatedBias (r n) T (r n).property hT) (z n) φ)) atTop
      (𝓝 (∫ m, Real.exp (-(T*GPSBump.evaluate (deficit φ nn) m)) ∂(ν:Measure (FiniteMeasure Z)))) := by
  let q n := activatedBias (r n) T (r n).property hT
  let f n := pulse (A n) (q n) (z n) φ
  let c n := (q n).val / (r n).val
  let M n := GPSBump.pivots (S n) (r n) (z n) (A n)
  have hc : Tendsto c atTop (𝓝 T) := by
    refine (GPSPoisson.tendsto_mark_rate (r:=fun n => (r n).val) T (fun n => NNReal.coe_pos.mpr (rp n)) r0).congr (fun n => ?_)
    change (1-Real.exp (-T*(r n).val))/(r n).val = (1-Real.exp (-((r n).val*T)))/(r n).val
    rw [neg_mul,mul_comm T]
  have q0 : Tendsto (fun n => (q n).val) atTop (𝓝 0) := by
    simpa [q,activatedBias] using (tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_exp.tendsto _).comp (r0.mul_const T).neg)
  have nn' (y : Z) : 0≤deficit φ nn y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn y)))
  have cv := GPSBump.scaled_measure_laplace weak (deficit φ nn) nn' (fun n => div_nonneg (q n).property.1 (r n).property) hT hc
  let L n := markedSpaceTime (S n) (f n)
  let J n := ∫ w, Real.exp (-spaceTimeMass (S n) (f n w)) ∂siteLaw half
  have conv : Tendsto J atTop (𝓝 (∫ m, Real.exp (-(T*GPSBump.evaluate (deficit φ nn) m)) ∂(ν:Measure (FiniteMeasure Z)))) := by
    refine cv.congr (fun n => ?_)
    rw [ProbabilityMeasure.toMeasure_map]
    let F (m : FiniteMeasure Z) := Real.exp (-(c n*GPSBump.evaluate (deficit φ nn) m))
    have mF : Continuous F := Real.continuous_exp.comp ((continuous_const.mul
      (FiniteMeasure.continuous_integral_boundedContinuousFunction (deficit φ nn))).neg)
    have mr := GPSBump.measurable_pivots (S n) (r n) (z n) (A n) (fun i _ => mA n i)
    refine (integral_map (f:=F) mr.aemeasurable mF.aestronglyMeasurable).trans ?_
    apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
    change Real.exp (-(c n*GPSBump.evaluate (deficit φ nn) (M n w))) = Real.exp (-spaceTimeMass _ _)
    rw [pulse_mass (A n) (S n) (r n) (rp n) (q n) (z n) φ nn]
  have small := q0.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
  have vanish : Tendsto (fun n => L n-J n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n => 2*(q n).val) atTop (𝓝 0) by simpa using q0.const_mul 2)
    filter_upwards [small] with n hn
    apply physical_spaceTime_poisson (S n) (q n) hn.le (pulse_measurable (A n) (mA n) (q n) (z n) φ)
    · intro w i _ u
      exact indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => nn _) _) _
    · intro w i _ u h
      by_cases hi : w∈A n i <;> simp [pulse,hi,show u∉Iic (q n) from not_le.mpr h]
  simpa only [sub_add_cancel,zero_add] using vanish.add conv

#print axioms pulse_mass
#print axioms physical_pivotal_driver
end KiwiLean.R404.Triangular.GPSMarks
