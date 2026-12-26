import KiwiLean.R033.WindowTwice
import KiwiLean.R033.WindowHistoryConvergence

/-! Continuity tests decorrelate from moving events on the remote suffix,
without a lower bound on the probability of those events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

theorem twiceEvent_moving_mixing {X : Type} [MeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {A : ℕ → Set X} {B : ℕ → Set X} (mb : ∀ n, MeasurableSet (B n))
    {b : ℝ} (tz : Tendsto (fun n => (P n : Measure X).real (B n)) atTop (𝓝 b))
    (ty : Tendsto (fun n => (twiceEvent (P n) (A n) : Measure X).real (B n)) atTop (𝓝 b)) :
    Tendsto (fun n => (P n : Measure X).real (B n ∩ A n) -
      b * (P n : Measure X).real (A n)) atTop (𝓝 0) := by
  let a n := (P n : Measure X).real (A n)
  let y n := (twiceEvent (P n) (A n) : Measure X).real (B n)
  let z n := (P n : Measure X).real (B n)
  change Tendsto y atTop (𝓝 b) at ty
  change Tendsto z atTop (𝓝 b) at tz
  have mul : Tendsto (fun n => (y n - b) * (1+a n)) atTop (𝓝 0) := by
    have small : Tendsto (fun n => |y n - b| * 2) atTop (𝓝 0) := by
      simpa using ((ty.sub_const b).abs.mul_const 2)
    apply squeeze_zero_norm _ small
    intro n
    have nn : 0 ≤ a n := measureReal_nonneg
    have up : a n ≤ 1 := (measureReal_mono (subset_univ (A n))).trans_eq probReal_univ
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+a n)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have lim : Tendsto (fun n => (y n-b)*(1+a n) - (z n-b)) atTop (𝓝 0) := by
    simpa using mul.sub (tz.sub_const b)
  apply lim.congr
  intro n
  have eq : y n * (1+a n) = z n + (P n : Measure X).real (B n ∩ A n) := by
    have nn : 0 ≤ a n := measureReal_nonneg
    exact (eq_div_iff (by positivity : 1 + a n ≠ 0)).mp (twiceEvent_real (P n) (A n) (mb n))
  change _ = _ - b * a n
  linarith only [eq]

theorem twiceEvent_mixing_of_prices {X : Type} [MeasurableSpace X]
    {P : ℕ → ProbabilityMeasure X} {A : ℕ → Set X} {B : Set X} (mb : MeasurableSet B)
    {b : ℝ} (tz : Tendsto (fun n => (P n : Measure X).real B) atTop (𝓝 b))
    (ty : Tendsto (fun n => (twiceEvent (P n) (A n) : Measure X).real B) atTop (𝓝 b)) :
    Tendsto (fun n => (P n : Measure X).real (B ∩ A n) -
      b * (P n : Measure X).real (A n)) atTop (𝓝 0) :=
  twiceEvent_moving_mixing (B:=fun _ => B) (fun _ => mb) tz ty

theorem twiceEvent_mixing {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {A : ℕ → Set X}
    (weak : Tendsto P atTop (𝓝 μ))
    (tilt : Tendsto (fun n => twiceEvent (P n) (A n)) atTop (𝓝 μ))
    {B : Set X} (mb : MeasurableSet B) (nb : (μ : Measure X) (frontier B) = 0) :
    Tendsto (fun n => (P n : Measure X).real (B ∩ A n) -
      (μ : Measure X).real B * (P n : Measure X).real (A n)) atTop (𝓝 0) := by
  apply twiceEvent_mixing_of_prices mb
  · exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak nb)
  · exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' tilt nb)

theorem WindowHistories.mixing {F : FBM.{0} (1/2)}
    {P : ℕ → ProbabilityMeasure ReverseHistory} {s : ℝ} {l : ℕ → ℝ}
    {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ} (p : WindowHistories F P s l K g)
    {f : ℝ → ℝ} (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t)
    (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ))
    {A : ℕ → Set ReverseHistory} (remote : RemoteEvents A)
    {B : Set ReverseHistory} (mb : MeasurableSet B) (nb : (μ : Measure ReverseHistory) (frontier B) = 0) :
    Tendsto (fun n => (P n : Measure ReverseHistory).real (B ∩ A n) -
      (μ : Measure ReverseHistory).real B * (P n : Measure ReverseHistory).real (A n)) atTop (𝓝 0) := by
  obtain ⟨C,cn,price⟩ := reverseWindow_posterior F
  have bound : WindowHeightBound F C := fun wide cover _ cg gp j _ => price wide cover cg gp j
  apply twiceEvent_mixing weak _ mb nb
  exact (p.tilt (by norm_num : (1:ℝ) ≤ 2)).tendsto (p.twice remote) cf fp agree cn bound
    strictMono_id weak

#print axioms WindowHistories.mixing
end KiwiLean.R033
