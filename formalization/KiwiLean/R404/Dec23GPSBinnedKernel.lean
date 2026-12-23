import KiwiLean.R404.Dec23GPSClockIntervals

/-! Conditional Laplace kernel on finite disjoint intervals of *physical*
time. Tests may differ in every bin. Uniform deterministic error is
independent of the configuration, retained count and their total intensity. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks
variable {J Z : Type*} [Fintype J] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable {T : ℝ} (B : ClockBins J T)

def ClockBins.bill (φ : J→ Z →ᵇ ℝ) (nn : ∀j z,0≤φ j z) : Z →ᵇ ℝ :=
  ∑ j, (B.stop j - B.start j) • deficit (φ j) (nn j)

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ClockBins.bill_val (φ : J→ Z →ᵇ ℝ) (nn : ∀j z,0≤φ j z) (z : Z) :
    B.bill φ nn z = ∑j, (B.stop j-B.start j)*(1-Real.exp (-φ j z)) := by
  change (BoundedContinuousFunction.evalCLM ℝ z) (∑j, (B.stop j-B.start j) • deficit (φ j) (nn j)) = _
  rw [map_sum];rfl

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ClockBins.bill_nn (φ : J→ Z →ᵇ ℝ) (nn : ∀j z,0≤φ j z) (z : Z) : 0≤B.bill φ nn z := by
  rw [B.bill_val];exact Finset.sum_nonneg (fun j _ => mul_nonneg (sub_nonneg.mpr (B.ordered j))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn j z)))))

def ClockBins.stim {r : ℝ} (hr : 0≤r) (A : Site→Set Config) (z : Site→Z) (φ : J→ Z →ᵇ ℝ)
    (w : Config) (i : Site) (u : Bias) : ℝ := (A i).indicator (fun _ => B.step hr (fun j => φ j (z i)) u) w

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ClockBins.stim_meas {r : ℝ} (hr : 0≤r) (A : Site→Set Config) (mA : ∀i,MeasurableSet (A i))
    (z : Site→Z) (φ : J→ Z →ᵇ ℝ) : measurableStimulus (B.stim hr A z φ) := by
  intro i
  have E : (fun p : Config × Bias => B.stim hr A z φ p.1 i p.2) =
      (Prod.fst ⁻¹' A i).indicator (fun p => B.step hr (fun j => φ j (z i)) p.2) := by
    funext p;by_cases e : p.1∈A i <;> simp [stim,e]
  rw [E]
  exact ((Finset.measurable_fun_sum _ (fun j _ => measurable_const.indicator measurableSet_Ioc)).comp measurable_snd).indicator (measurable_fst (mA i))

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ClockBins.stim_nn {r : ℝ} (hr : 0≤r) (A : Site→Set Config) (z : Site→Z) (φ : J→ Z →ᵇ ℝ)
    (nn : ∀j y,0≤φ j y) (w : Config) (i : Site) (u : Bias) : 0≤B.stim hr A z φ w i u :=
  indicator_nonneg (fun _ _ => Finset.sum_nonneg (fun j _ =>
    indicator_nonneg (fun _ _ => nn j (z i)) _)) _

omit [MeasurableSpace Z] [OpensMeasurableSpace Z] in
theorem ClockBins.stim_off {r : ℝ} (hr : 0≤r) (hT : 0≤T) (A : Site→Set Config) (z : Site→Z)
    (φ : J→ Z →ᵇ ℝ) (w : Config) (i : Site) {u : Bias} (away : activatedBias r T hr hT<u) :
    B.stim hr A z φ w i u = 0 := by
  have cut : B.step hr (fun j => φ j (z i)) u=0 := B.outside hr _ (fun j h => away.not_ge (h.2.trans
    (GPSPlane.activated_mono hr ((B.start0 j).trans (B.ordered j)) hT (B.stopT j))))
  by_cases e : w∈A i <;> simp [stim,e,cut]

theorem ClockBins.total {r : ℝ≥0} (S : Finset Site) (A : Site→Set Config) (z : Site→Z)
    (φ : J→ Z →ᵇ ℝ) (nn : ∀j y,0≤φ j y) (w : Config) :
    GPSBump.evaluate (B.bill φ nn) (GPSBump.pivots S r z A w)*Real.exp (-((r:ℝ)*T)) ≤
      spaceTimeMass S (B.stim r.property A z φ w) ∧
    spaceTimeMass S (B.stim r.property A z φ w) ≤ GPSBump.evaluate (B.bill φ nn) (GPSBump.pivots S r z A w) := by
  rw [GPSBump.evaluate_pivots,spaceTimeMass,Finset.mul_sum,Finset.sum_mul]
  have cell (i : Site) := B.mass_sandwich r.property (fun j => φ j (z i)) (fun j => nn j (z i))
  have active (i : Site) (h : w∈A i) :
      B.stim r.property A z φ w i=B.step r.property (fun j => φ j (z i)) := by
    funext u;exact indicator_of_mem h _
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · by_cases e : w∈A i
    · simp only [active i e,indicator_of_mem e,B.bill_val]
      exact (cell i).1
    · simp [stim,e,singleMass]
  · by_cases e : w∈A i
    · simpa only [active i e,indicator_of_mem e,B.bill_val] using (cell i).2
    · simp [stim,e,singleMass]

theorem ClockBins.kernel_error {r : ℝ≥0} (hT : 0≤T) (S : Finset Site) (A : Site→Set Config)
    (mA : ∀i,MeasurableSet (A i)) (z : Site→Z) (φ : J→ Z →ᵇ ℝ) (nn : ∀j y,0≤φ j y)
    (w : Config) (small : (activatedBias r T r.property hT).val≤1/2) :
    |spaceTimeLaplace S (B.stim r.property A z φ w)-Real.exp (-(GPSBump.evaluate (B.bill φ nn) (GPSBump.pivots S r z A w)))| ≤
      2*(activatedBias r T r.property hT).val+(Real.exp ((r:ℝ)*T)-1) := by
  let f := B.stim r.property A z φ
  let m := spaceTimeMass S (f w)
  let p := GPSBump.evaluate (B.bill φ nn) (GPSBump.pivots S r z A w)
  let e := (r:ℝ)*T
  have M := B.total (r:=r) S A z φ nn w
  have lo : p*Real.exp (-e)≤m := M.1
  have hi : m≤p := M.2
  have H := mul_le_mul_of_nonneg_right lo (Real.exp_pos e).le
  rw [mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one] at H
  have finite := spaceTime_poisson_bound S (activatedBias r T r.property hT) small (f w)
    (fun i _ => (B.stim_meas r.property A mA z φ i).comp (measurable_const.prodMk measurable_id))
    (fun i _ u => B.stim_nn r.property A z φ nn w i u) (fun i _ _ a => B.stim_off r.property hT A z φ w i a)
  exact (abs_sub_le (spaceTimeLaplace S (f w)) (Real.exp (-m)) (Real.exp (-p))).trans
    (add_le_add finite (dosage_error (mul_nonneg r.property hT) hi H))

#print axioms ClockBins.total
#print axioms ClockBins.kernel_error
end KiwiLean.R404.Triangular.GPSMarks
