import KiwiLean.R404.Dec23GPSMixedOmission
import KiwiLean.R404.Dec23GPSPhysicalDGLZCost
import KiwiLean.R404.Dec23GPSShiftedGridKeep
import KiwiLean.R404.Dec23GPSInitialPrice

noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSMarks GPSQuad
open KiwiLean.R404.GPSScale

/-- Entire signed window, tested in the literal compact hereditary quad
metric. No quantitative marked-environment estimate occurs among the inputs. -/
theorem signed_window_of_mixed_disks {D:ℝ→Set Site} {B:ℝ} {N:ℕ}
    (disks:PhysicalArm.DiskMasks D B) (P:UnmarkedMixedFour D N)
    (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (dp : 0<δ)
    {T M : ℝ} (non : 0≤T) (M0 : 0≤M) {rate : ℝ→ℝ} (rate0 : ∀R,0≤rate R)
    (rate_bound : ∀ᶠ R in atTop,rate R*R^(3/4:ℝ)≤M)
    (shift:ℝ→ℂ) (drift:∀e>0,‖shift e‖≤e/128) :
    ∀ε>0,∀ᶠ e in 𝓝[>] (0:ℝ),∀ᶠ R in atTop,∀rp:0<R,
      markLaw.real {m|∃s∈Icc (-T) T, δ≤dist (encode R rp (process (rate R) (rate0 R) m s))
        (encode R rp (signedCut (rate R) (rate0 R) (Absolute.shiftedKeep e R (shift e)) m s))}≤ε := by
  obtain ⟨A,A1,coef,short,static⟩:=dyadic_mixed_constants disks P
  apply window_of_one_point d hd dp non M0 rate0 rate_bound (fun e R=>Absolute.shiftedKeep e R (shift e))
    (fun e R i=>Absolute.shiftedKeep_measurable e R (shift e) i) (fun e ep=>(Absolute.shifted_retention ep (drift e ep)).mono (fun _ H i w=>(H i w).1))
  apply mixed_omitted_point_vanishes A A1 coef short static (L:=T*M)
  filter_upwards [rate_bound,eventually_ge_atTop (0:ℝ)] with R h R0
  have P : (activatedBias (rate R) T (rate0 R) non).val≤T*rate R := by
    change 1-Real.exp (-(rate R*T))≤_
    linarith only [Real.add_one_le_exp (-(rate R*T))]
  exact (mul_le_mul_of_nonneg_right P (Real.rpow_nonneg R0 _)).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left h non)
#print axioms signed_window_of_mixed_disks
#print axioms mixed_omitted_point_vanishes
end KiwiLean.R404.Triangular.GPSPlane
