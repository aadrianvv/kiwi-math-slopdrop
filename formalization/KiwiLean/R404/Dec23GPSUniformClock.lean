import KiwiLean.R404.Dec23GPSUniformMarks
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Invert the literal exponential GPS clock on the common iid marks
uniformly over all interior biases. No near-critical limit is assumed. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory

namespace KiwiLean.R404.Triangular.GPSMarks

def rawBias (rate t : ℝ) : ℝ :=
  if t < 0 then Real.exp (rate*t)/2 else 1 - Real.exp (-(rate*t))/2

theorem rawBias_mem (rate t : ℝ) (hr : 0 ≤ rate) : rawBias rate t ∈ Icc (0 : ℝ) 1 := by
  unfold rawBias
  split_ifs with h
  · have H := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr h.le)
    exact ⟨by positivity,by linarith⟩
  · have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (not_lt.mp h)))
    have P := Real.exp_pos (-(rate*t))
    exact ⟨by linarith,by linarith⟩

def biasAt (rate : ℝ) (hr : 0 ≤ rate) (t : ℝ) : Bias :=
  ⟨rawBias rate t,rawBias_mem rate t hr⟩

def timeOfBias (rate p : ℝ) : ℝ :=
  if p < 1/2 then Real.log (2*p)/rate else -Real.log (2*(1-p))/rate

theorem biasAt_timeOfBias {rate : ℝ} (hr : 0 < rate) (p : Bias)
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    biasAt rate hr.le (timeOfBias rate p) = p := by
  apply Subtype.ext
  change rawBias rate (timeOfBias rate p) = _
  rcases hp with ⟨h0,h1⟩
  unfold timeOfBias
  split_ifs with h
  · have hp0 : 0 < 2*(p : ℝ) := by linarith
    have hl := Real.log_neg hp0 (show 2*(p:ℝ) < 1 by linarith)
    rw [rawBias,ite_eq_left (div_neg_of_neg_of_pos hl hr)]
    have he : rate * (Real.log (2*(p:ℝ)) / rate) = Real.log (2*(p:ℝ)) := by field_simp
    rw [he, Real.exp_log hp0]
    ring
  · have hp0 : 0 < 2*(1-(p:ℝ)) := by linarith
    have hl := Real.log_nonpos hp0.le (show 2*(1-(p:ℝ)) ≤ 1 by linarith)
    rw [rawBias,ite_eq_right (not_lt.mpr (div_nonneg (neg_nonneg.mpr hl) hr.le))]
    have he : -(rate * (-Real.log (2*(1-(p:ℝ))) / rate)) = Real.log (2*(1-(p:ℝ))) := by field_simp
    rw [he,Real.exp_log hp0]
    ring

theorem monotone_rawBias {rate : ℝ} (hr : 0 ≤ rate) : Monotone (rawBias rate) := by
  intro t s hts
  by_cases hs : s < 0
  · rw [rawBias,ite_eq_left (hts.trans_lt hs),rawBias,ite_eq_left hs]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts hr)) (by norm_num)
  by_cases ht : t < 0
  · rw [rawBias,ite_eq_left ht,rawBias,ite_eq_right hs]
    have H := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr ht.le)
    have J := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr (not_lt.mp hs)))
    linarith
  · rw [rawBias,ite_eq_right ht,rawBias,ite_eq_right hs]
    have H := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hts hr))
    linarith

def process (rate : ℝ) (hr : 0 ≤ rate) (m : Marks) (t : ℝ) : Config :=
  configuration (biasAt rate hr t) m

theorem process_marginal {rate : ℝ} (hr : 0 < rate) (p : Bias)
    (hp : (p : ℝ) ∈ Ioo (0 : ℝ) 1) :
    MeasurePreserving (fun m => process rate hr.le m (timeOfBias rate p)) markLaw (siteLaw p) := by
  simp only [process, biasAt_timeOfBias hr p hp]
  exact measurePreserving_configuration p

theorem process_monotone {rate : ℝ} (hr : 0 ≤ rate) (m : Marks) {t s : ℝ}
    (hts : t ≤ s) (x : Site) : process rate hr m t x = true → process rate hr m s x = true :=
  monotone_configuration m (show biasAt rate hr t ≤ biasAt rate hr s from monotone_rawBias hr hts) x

#print axioms biasAt_timeOfBias
#print axioms process_marginal
#print axioms process_monotone
end KiwiLean.R404.Triangular.GPSMarks
