import KiwiLean.R404.Dec23GPSUniformClock
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field

/-! Exact time-space identity for the physical coupled bias, not just
a first-order approximation. It is valid away from time zero; it makes
no assertion that critical stability follows from off-critical limits. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSMarks

def powerRate (R : ℝ) : ℝ := R ^ (-(3/4:ℝ))
theorem powerRate_pos {R : ℝ} (rp : 0<R) : 0<powerRate R := Real.rpow_pos_of_pos rp _
def signTime (t : ℝ) : ℝ := if t<0 then -1 else 1
def spaceFactor (t : ℝ) : {x : ℝ // 0<x} :=
  if h : t=0 then ⟨1,zero_lt_one⟩ else ⟨|t| ^ (-(4/3:ℝ)),Real.rpow_pos_of_pos (abs_pos.mpr h) _⟩

theorem powerRate_rescale {t R : ℝ} (ht : t≠0) (rp : 0<R) :
    powerRate ((spaceFactor t).val*R) = |t| *powerRate R := by
  rw [spaceFactor,dite_eq_right ht]
  unfold powerRate
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) rp.le,← Real.rpow_mul (abs_nonneg _)]
  norm_num

theorem sign_identity (t : ℝ) : |t| *signTime t = t := by
  by_cases h : t<0
  · rw [signTime,ite_eq_left h,abs_of_neg h];ring
  · rw [signTime,ite_eq_right h,abs_of_nonneg (le_of_not_gt h),mul_one]

theorem bias_rescale {t R : ℝ} (ht : t≠0) (rp : 0<R) :
    biasAt (powerRate ((spaceFactor t).val*R)) (powerRate_pos (mul_pos (spaceFactor t).property rp)).le (signTime t) =
      biasAt (powerRate R) (powerRate_pos rp).le t := by
  apply Subtype.ext
  change rawBias _ (signTime t) = rawBias _ t
  have E : powerRate ((spaceFactor t).val*R)*signTime t = powerRate R*t := by
    calc
      _ = powerRate R*(|t| *signTime t) := by rw [powerRate_rescale ht rp]; ring
      _ = _ := by rw [sign_identity]
  by_cases h : t<0
  · have neg : signTime t<0 := by simp [signTime,h]
    simp only [rawBias,ite_eq_left h,ite_eq_left neg,E]
  · have pos : ¬signTime t<0 := by simp [signTime,h]
    simp only [rawBias,ite_eq_right h,ite_eq_right pos,E]

theorem spaceFactor_tendsto {t : ℝ} (ht : t≠0) {ts : ℕ → ℝ} (time : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun n => spaceFactor (ts n)) atTop (𝓝 (spaceFactor t)) := by
  apply tendsto_subtype_rng.mpr
  have h := time.abs.rpow_const (p:= -(4/3:ℝ)) (Or.inl (abs_ne_zero.mpr ht))
  rw [spaceFactor,dite_eq_right ht]
  refine h.congr' ?_
  filter_upwards [time.eventually (isOpen_ne.mem_nhds ht)] with n hn
  simp only [spaceFactor,dite_eq_right hn]

theorem signTime_eventually {t : ℝ} (ht : t≠0) {ts : ℕ → ℝ} (time : Tendsto ts atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ts n≠0 ∧ signTime (ts n) = signTime t := by
  rcases lt_or_gt_of_ne ht with neg|pos
  · filter_upwards [time.eventually (gt_mem_nhds neg)] with n hn
    exact ⟨hn.ne,by simp [signTime,hn,neg]⟩
  · filter_upwards [time.eventually (lt_mem_nhds pos)] with n hn
    exact ⟨hn.ne',by simp [signTime,not_lt.mpr hn.le,not_lt.mpr pos.le]⟩

#print axioms bias_rescale
#print axioms spaceFactor_tendsto
end KiwiLean.R404.Triangular.GPSMarks
