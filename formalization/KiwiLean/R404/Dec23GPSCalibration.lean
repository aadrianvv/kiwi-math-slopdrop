import KiwiLean.R404.Dec23GPSUniformClock

/-! Express the process calibration in exactly the signed-log convention
of the native physical clock. The statement starts from a genuine process
on uniform marks, not a purported path-law marginal oracle. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

def signedLogTime (r p : ℝ) : ℝ :=
  -(if p-1/2 < 0 then -1 else if p-1/2 = 0 then 0 else 1)
    * Real.log (1-2*|p-1/2|) / r

theorem timeOfBias_eq_signedLogTime (r p : ℝ) : timeOfBias r p = signedLogTime r p := by
  rcases lt_trichotomy p (1/2 : ℝ) with h|h|h
  · have v := sub_neg.mpr h
    have H : 1-2*|p-1/2| = 2*p := by rw [abs_of_neg v]; ring
    rw [timeOfBias,ite_eq_left h,signedLogTime,ite_eq_left v,H]; ring
  · subst p
    norm_num [timeOfBias,signedLogTime,Real.log_one]
  · have v := sub_pos.mpr h
    have H : 1-2*|p-1/2| = 2*(1-p) := by rw [abs_of_pos v]; ring
    rw [timeOfBias,ite_eq_right h.not_gt,signedLogTime,ite_eq_right v.not_gt,ite_eq_right v.ne',H]; ring

theorem signedLogTime_slice {r : ℝ} (hr : 0 < r) (p : Bias)
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (fun m => process r hr.le m (signedLogTime r p)) markLaw (siteLaw p) := by
  rw [← timeOfBias_eq_signedLogTime]
  exact process_marginal hr p hp

/-- Once a physical rate is positive the exact marginal is correct for
*every* p in (0,1). The threshold in R is independent of p and its target
time. At nonpositive rates the placeholder is immaterial. -/
theorem cofinal_marked_slices (rate : ℝ → ℝ) (hr : ∀ᶠ R in atTop, 0 < rate R) :
    ∀ᶠ R in atTop, ∀ p : Bias, (p : ℝ) ∈ Ioo (0:ℝ) 1 →
      MeasurePreserving (fun m => process (max (rate R) 0) (le_max_right _ _) m
        (signedLogTime (rate R) p)) markLaw (siteLaw p) := by
  filter_upwards [hr] with R H
  intro p hp
  have E (c : ℝ) (hc : 0 ≤ c) (eq : c = rate R) :
      MeasurePreserving (fun m => process c hc m (signedLogTime (rate R) p)) markLaw (siteLaw p) := by
    subst c
    exact signedLogTime_slice H p hp
  exact E _ _ (max_eq_left H.le)

#print axioms signedLogTime_slice
#print axioms cofinal_marked_slices
end KiwiLean.R404.Triangular.GPSMarks
