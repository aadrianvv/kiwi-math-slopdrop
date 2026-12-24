import KiwiLean.R404.CutoffNeutral
import KiwiLean.R404.Dec23GPSPhysicalOmittedPrice

/-! # Signed cutoff at critically important sites

The finite recurrence uses the two-by-two annulus estimate
for a freely filled centre. This uses only the proved critical
four-arm bounds and no hypothesis on other colour orders. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks GPSQuad
open KiwiLean.R404.GPSScale

theorem omitted_neutral {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (q : ℝ→Bias) {L : ℝ} (rate : ∀ᶠ R in atTop,(q R).val*R^(3/4:ℝ)≤L) :
    ∀r>0,∀b>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,
      R^(5/4:ℝ)*originRisk (microRadius e R) (macroRadius r R) (q R)≤b := by
  obtain ⟨A,A1,coef,short,static⟩ := neutral_price dp order
  exact omitted_point_vanishes_priced neutral neutral_dom A A1 coef short static q rate

/-- The probability of a discrepancy in the entire signed window
goes to zero when the very short initial arms are omitted. -/
theorem signed_window_of_order {d₀ : ℝ} (dp₀ : 0 < d₀)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d₀)
    (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M) {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤M)
    (keep : ℝ→ℝ→Config→Set Site) (meas : ∀e R i, MeasurableSet {w | i∈keep e R w})
    (includes : ∀e>0, ∀ᶠ R in atTop, ∀i w, physicalArms i (microRadius e R) w → i∈keep e R w) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (keep e R) m s))}≤ε := by
  apply window_of_one_point d hd dp non M0 rate0 rate_bound keep meas includes
  apply omitted_neutral dp₀ order (L:=T*M)
  filter_upwards [rate_bound,eventually_ge_atTop (0:ℝ)] with R h R0
  have P : (activatedBias (rate R) T (rate0 R) non).val≤T*rate R := by
    change 1-Real.exp (-(rate R*T))≤_
    linarith only [Real.add_one_le_exp (-(rate R*T))]
  exact (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg R0 _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left h non)

#print axioms omitted_neutral
#print axioms signed_window_of_order
end KiwiLean.R404.Triangular.GPSPlane
