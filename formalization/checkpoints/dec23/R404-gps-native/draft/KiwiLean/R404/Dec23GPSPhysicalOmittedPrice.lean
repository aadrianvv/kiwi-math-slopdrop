import KiwiLean.R404.Dec23GPSOriginScaleLimit
import KiwiLean.R404.Dec23GPSInitialPrice

noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks GPSQuad
open KiwiLean.R404.GPSScale

/-- Entire signed window, tested in the literal compact hereditary quad
metric. No quantitative marked-environment estimate occurs among the inputs. -/
theorem signed_window_of_static (A : ℝ) (A1 : 1≤A) (coef : 25*alpha^8≤A) (short : alpha^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw half).real (staticEvent (4*2^i) (2^(j-3)))≤A*(alpha^i/alpha^j))
    (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M) {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤M)
    (keep : ℝ→ℝ→Config→Set Site) (meas : ∀e R i, MeasurableSet {w | i∈keep e R w})
    (includes : ∀e>0, ∀ᶠ R in atTop, ∀i w, physicalArms i (microRadius e R) w → i∈keep e R w) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (keep e R) m s))}≤ε := by
  apply window_of_one_point d hd dp non M0 rate0 rate_bound keep meas includes
  apply omitted_point_vanishes A A1 coef short static (L:=T*M)
  filter_upwards [rate_bound,eventually_ge_atTop (0:ℝ)] with R h R0
  have P : (activatedBias (rate R) T (rate0 R) non).val≤T*rate R := by
    change 1-Real.exp (-(rate R*T))≤_
    linarith only [Real.add_one_le_exp (-(rate R*T))]
  exact (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg R0 _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left h non)
#print axioms signed_window_of_static
#print axioms omitted_point_vanishes
end KiwiLean.R404.Triangular.GPSPlane
