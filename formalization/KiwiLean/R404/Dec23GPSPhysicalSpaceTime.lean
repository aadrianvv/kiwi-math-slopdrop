import KiwiLean.R404.Dec23GPSIndependentPhysicalClocks
import KiwiLean.R404.Dec23GPSSpaceTimePoisson
import Mathlib.MeasureTheory.Integral.Prod

/-! The driving space-time marks on *physical* near-critical percolation.
For any nonlocal critical test or cutoff and each time-dependent stimulus
one obtains the Cox Laplace formula with uniform, explicit absolute error
2q, where q is the largest activation probability in the window. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
namespace KiwiLean.R404.Triangular.GPSMarks

def testField (S : Finset Site) (f : Config → Site → Bias → ℝ) (p : Config × Marks) : ℝ :=
  Real.exp (-(∑ i : S, f p.1 i (p.2 i)))
def markedSpaceTime (S : Finset Site) (f : Config → Site → Bias → ℝ) :=
  ∫ m, testField S f (splitField m) ∂markLaw
def measurableStimulus (f : Config → Site → Bias → ℝ) := ∀ i, Measurable (fun p : Config × Bias => f p.1 i p.2)

theorem measurable_testField (S : Finset Site) {f : Config → Site → Bias → ℝ} (mf : measurableStimulus f) :
    Measurable (testField S f) := Real.continuous_exp.measurable.comp
      ((Finset.measurable_fun_sum _ (fun (i:S) _ =>
        (mf i).comp (measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd)))).neg)

theorem physical_spaceTime_eq (S : Finset Site) {f : Config → Site → Bias → ℝ} (mf : measurableStimulus f)
    (nn : ∀ w i, i ∈ S → ∀ u, 0≤f w i u) :
    markedSpaceTime S f = ∫ w, spaceTimeLaplace S (f w) ∂siteLaw half := by
  let P := (siteLaw half).prod markLaw
  have B (p : Config × Marks) : ‖testField S f p‖ ≤ 1 := by
    change |Real.exp _| ≤ 1
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Finset.sum_nonneg (fun i _ => nn p.1 i i.property (p.2 i)))
  have int : Integrable (testField S f) P := (integrable_const 1).mono'
    (measurable_testField S mf).aestronglyMeasurable (Eventually.of_forall B)
  unfold markedSpaceTime
  rw [← integral_map physical_split_field.measurable.aemeasurable (measurable_testField S mf).aestronglyMeasurable,
    physical_split_field.map_eq,integral_prod _ int]
  refine integral_congr_ae (Eventually.of_forall (fun w => ?_))
  let L (u : S → Bias) := Real.exp (-(∑ i : S, f w i (u i)))
  have ml : Measurable L := Real.continuous_exp.measurable.comp ((Finset.measurable_fun_sum _
    (fun (i:S) _ => (mf i).comp (measurable_const.prodMk (measurable_pi_apply i)))).neg)
  exact integral_restrict_infinitePi (fun _ : Site => (volume : Measure Bias)) (s:=S) (f:=L) ml.aestronglyMeasurable

theorem physical_spaceTime_poisson (S : Finset Site) (q : Bias) (hh : q.val≤1/2)
    {f : Config → Site → Bias → ℝ} (mf : measurableStimulus f)
    (nn : ∀ w i, i∈S → ∀ u,0≤f w i u) (supp : ∀ w i, i∈S → ∀ u, q<u → f w i u=0) :
    |markedSpaceTime S f - ∫ w, Real.exp (-spaceTimeMass S (f w)) ∂siteLaw half| ≤ 2*q.val := by
  let L (w : Config) := spaceTimeLaplace S (f w)
  let A (w : Config) := spaceTimeMass S (f w)
  have fme (w : Config) (i : Site) : Measurable (f w i) := (mf i).comp (measurable_const.prodMk measurable_id)
  have cell (w : Config) (i : Site) (hi : i∈S) := singleMass_le q (fme w i) (nn w i hi) (supp w i hi)
  have mA : Measurable A := Finset.measurable_fun_sum _ (fun i _ =>
    (measurable_const.sub (Real.continuous_exp.measurable.comp (mf i).neg)).stronglyMeasurable.integral_prod_right'.measurable)
  have measurableL : Measurable L := by
    have H : Measurable (fun p : Config × (S → Bias) => Real.exp (-(∑ i : S, f p.1 i (p.2 i)))) :=
      Real.continuous_exp.measurable.comp ((Finset.measurable_fun_sum _ (fun (i:S) _ =>
        (mf i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))).neg)
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  have intL : Integrable L (siteLaw half) := by
    apply (integrable_const 1).mono' measurableL.aestronglyMeasurable
    refine Eventually.of_forall (fun w => ?_)
    dsimp [L]
    rw [spaceTimeLaplace_product S (f w) (fun i _ => fme w i) (nn w)]
    have each (i) (hi : i∈S) : 1-singleMass (f w i) ∈ Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr ((cell w i hi).2.trans q.property.2),sub_le_self _ (cell w i hi).1⟩
    exact (abs_of_nonneg (Finset.prod_nonneg (fun i hi => (each i hi).1))).trans_le
      (Finset.prod_le_one₀ (fun i hi => (each i hi).1) (fun i hi => (each i hi).2))
  have intE : Integrable (fun w => Real.exp (-A w)) (siteLaw half) := (integrable_const 1).mono'
    (Real.continuous_exp.measurable.comp mA.neg).aestronglyMeasurable (Eventually.of_forall
      (fun w => (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg (fun i hi => (cell w i hi).1))))))
  rw [physical_spaceTime_eq S mf nn]
  change |(∫ w, L w ∂siteLaw half) - ∫ w, Real.exp (-A w) ∂siteLaw half| ≤ _
  rw [← integral_sub intL intE]
  simpa using
    (norm_integral_le_of_norm_le_const (μ:=siteLaw half) (f:=fun w => L w-Real.exp (-A w))
      (Eventually.of_forall (fun w => spaceTime_poisson_bound S q hh (f w) (fun i _ => fme w i) (nn w) (supp w))))

#print axioms physical_spaceTime_eq
#print axioms physical_spaceTime_poisson
end KiwiLean.R404.Triangular.GPSMarks
