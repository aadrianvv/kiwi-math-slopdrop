import KiwiLean.R404.Dec23GPSUncoloredPivotalDriver
import KiwiLean.R404.Dec23GPSSignedCutoffDriver

/-! Joint positive/negative spatial Laplace tests of the continuum driving
attempts in [-T,T]. Conditional on the unmarked critical pivotal measure,
both time directions have independent Poisson driving marks on one and the
same underlying mass. The prelimit statistic is on the physical marks
and one independent dummy field, with the original colored process
unchanged samplewise at every signed time. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

theorem signed_unmarked_driver (S : ℕ → Finset Site) (r : ℕ → ℝ≥0)
    (rp : ∀ n, 0<r n) (r0 : Tendsto (fun n => (r n).val) atTop (𝓝 0)) {T : ℝ} (hT : 0≤T)
    (z : ℕ → Site → Z) (A : ℕ → Site → Set Config) (mA : ∀ n i, MeasurableSet (A n i))
    (ν : ProbabilityMeasure (FiniteMeasure Z)) (weak : Tendsto (fun n =>
      criticalFieldLaw.map (GPSBump.pivots (S n) (r n) (z n) (A n))) atTop (𝓝 ν))
    (φ ψ : Z →ᵇ ℝ) (nn : ∀ z,0≤φ z) (nn' : ∀ z,0≤ψ z) :
    Tendsto (fun n => signedLaplace (S n)
      (pulse (A n) (activatedBias (r n) T (r n).property hT) (z n) φ)
      (pulse (A n) (activatedBias (r n) T (r n).property hT) (z n) ψ)) atTop
      (𝓝 (∫ m, Real.exp (-(T*GPSBump.evaluate (deficit φ nn + deficit ψ nn') m)) ∂(ν:Measure (FiniteMeasure Z)))) := by
  let q n := activatedBias (r n) T (r n).property hT
  let f n := pulse (A n) (q n) (z n) φ
  let g n := pulse (A n) (q n) (z n) ψ
  let c n := (q n).val / (r n).val
  let M n := GPSBump.pivots (S n) (r n) (z n) (A n)
  let b := deficit φ nn+deficit ψ nn'
  have hc : Tendsto c atTop (𝓝 T) := by
    refine (GPSPoisson.tendsto_mark_rate (r:=fun n => (r n).val) T (fun n => NNReal.coe_pos.mpr (rp n)) r0).congr (fun n => ?_)
    change (1-Real.exp (-T*(r n).val))/(r n).val = (1-Real.exp (-((r n).val*T)))/(r n).val
    rw [neg_mul,mul_comm T]
  have q0 : Tendsto (fun n => (q n).val) atTop (𝓝 0) := by
    simpa [q,activatedBias] using (tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_exp.tendsto _).comp (r0.mul_const T).neg)
  have nb (y : Z) : 0≤b y := add_nonneg
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn y))))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn' y))))
  have cv := GPSBump.scaled_measure_laplace weak b nb (fun n => div_nonneg (q n).property.1 (r n).property) hT hc
  let L n := signedLaplace (S n) (f n) (g n)
  let J n := ∫ w, Real.exp (-(spaceTimeMass (S n) (f n w)+spaceTimeMass (S n) (g n w))) ∂siteLaw half
  have E (m : FiniteMeasure Z) : GPSBump.evaluate b m =
      GPSBump.evaluate (deficit φ nn) m + GPSBump.evaluate (deficit ψ nn') m :=
    integral_add ((deficit φ nn).integrable (μ:=(m:Measure Z))) ((deficit ψ nn').integrable (μ:=(m:Measure Z)))
  have conv : Tendsto J atTop (𝓝 (∫ m, Real.exp (-(T*GPSBump.evaluate b m)) ∂(ν:Measure (FiniteMeasure Z)))) := by
    refine cv.congr (fun n => ?_)
    rw [ProbabilityMeasure.toMeasure_map]
    let F (m : FiniteMeasure Z) := Real.exp (-(c n*GPSBump.evaluate b m))
    have mF : Continuous F := Real.continuous_exp.comp ((continuous_const.mul
      (FiniteMeasure.continuous_integral_boundedContinuousFunction b)).neg)
    have mr := GPSBump.measurable_pivots (S n) (r n) (z n) (A n) (fun i _ => mA n i)
    refine (integral_map (f:=F) mr.aemeasurable mF.aestronglyMeasurable).trans ?_
    apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
    change Real.exp (-(c n*GPSBump.evaluate b (M n w))) =
      Real.exp (-(spaceTimeMass _ _+spaceTimeMass _ _))
    rw [E,mul_add,pulse_mass (A n) (S n) (r n) (rp n) (q n) (z n) φ nn,
      pulse_mass (A n) (S n) (r n) (rp n) (q n) (z n) ψ nn']
  have small := q0.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))
  have vanish : Tendsto (fun n => L n-J n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n => 2*((q n).val+(q n).val)) atTop (𝓝 0) by simpa using (q0.add q0).const_mul 2)
    filter_upwards [small] with n hn
    refine signed_laplace_bound (S n) (pulse_measurable (A n) (mA n) (q n) (z n) φ)
      (pulse_measurable (A n) (mA n) (q n) (z n) ψ) ?_ ?_ (q n) (q n) hn.le hn.le ?_ ?_
    · intro w i _ u
      exact indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => nn _) _) _
    · intro w i _ u
      exact indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => nn' _) _) _
    · intro w i _ u h
      by_cases hi : w∈A n i <;> simp [pulse,hi,show u∉Iic (q n) from not_le.mpr h]
    · intro w i _ u h
      by_cases hi : w∈A n i <;> simp [pulse,hi,show u∉Iic (q n) from not_le.mpr h]
  simpa only [sub_add_cancel,zero_add] using vanish.add conv

#print axioms signed_unmarked_driver
end KiwiLean.R404.Triangular.GPSMarks
