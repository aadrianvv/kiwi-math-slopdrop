import KiwiLean.P4e.IncreasingDifferences
import KiwiLean.P4e.ScaledZeros
import Mathlib.Analysis.Convex.Continuous

/-! Convexity of the strict CDF in the log coordinate produces a
specific density on (0,1). Its integral on every compact subinterval
is exactly the probability of the corresponding half-open interval. -/
namespace KiwiLean.P4e
open Filter Set ProbabilityTheory MeasureTheory KiwiLean.P4b Real
open scoped Topology
noncomputable section

variable {H : ℝ} (F : FBM H)

def logBefore (t : ℝ) := before F (exp t)

theorem logBefore_mono : Monotone (logBefore F) :=
  fun _ _ h ↦ before_mono F (exp_le_exp.mpr h)

theorem logBefore_convex : ConvexOn ℝ (Iic 0) (logBefore F) :=
  convex_of_increasing_differences (logBefore_mono F) (increasing_log_difference F)

def flux (t : ℝ) := derivWithin (logBefore F) (Ioi t) t

def zeroDensity (z : ℝ) := flux F (log z) * z⁻¹

theorem flux_mono : MonotoneOn (flux F) (Iio 0) := by
  have h := (logBefore_convex F).monotoneOn_rightDeriv
  rw [interior_Iic] at h
  exact h

theorem flux_nonneg {z : ℝ} (hz : z < 0) : 0 ≤ flux F z := by
  have hi : z ∈ interior (Iic (0:ℝ)) := by rwa [interior_Iic,mem_Iio]
  have h := (logBefore_convex F).slope_le_leftDeriv_of_mem_interior
    (show z - 1 ∈ Iic (0:ℝ) from by rw [mem_Iic]; linarith) hi (by linarith)
  refine le_trans ?_ (h.trans ((logBefore_convex F).leftDeriv_le_rightDeriv_of_mem_interior hi))
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (logBefore_mono F (by linarith))) (by linarith)

theorem zeroDensity_nonneg {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    0 ≤ zeroDensity F z :=
  mul_nonneg (flux_nonneg F (log_neg hz hz')) (inv_nonneg.mpr hz.le)

theorem density_integrable {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    IntervalIntegrable (zeroDensity F) volume a b := by
  have hpos : ∀ t ∈ uIcc a b, 0 < t := by
    rw [uIcc_of_le hab]
    exact fun _ ht ↦ ha.trans_le ht.1
  have hneg : ∀ t ∈ uIcc a b, log t ∈ Iio (0:ℝ) := by
    intro t ht
    apply log_neg (hpos _ ht)
    rw [uIcc_of_le hab] at ht
    exact ht.2.trans_lt hb
  have hm : MonotoneOn (fun s ↦ flux F (log s)) (uIcc a b) := fun s hs t ht hst ↦
    flux_mono F (hneg s hs) (hneg t ht) (log_le_log (hpos s hs) hst)
  exact hm.intervalIntegrable.mul_continuousOn
    (continuousOn_id.inv₀ (fun s hs ↦ (hpos s hs).ne'))

theorem density_integral {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a ≤ b) :
    (∫ z in a..b, zeroDensity F z) =
      F.μ.real {ω | lastZero (F.block 1 ω) ∈ Ico a b} := by
  have hneg {z : ℝ} (hz : z ∈ Icc a b) : log z ∈ interior (Iic (0:ℝ)) := by
    rw [interior_Iic,mem_Iio]
    exact log_neg (ha.trans_le hz.1) (hz.2.trans_lt hb)
  have he : ContinuousOn (logBefore F ∘ log) (Icc a b) :=
    (logBefore_convex F).continuousOn_interior.comp
      (continuousOn_id.log (fun _ hz ↦ (ha.trans_le hz.1).ne')) (fun _ hz ↦ hneg hz)
  have hd : ∀ z ∈ Ioo a b, HasDerivWithinAt (logBefore F ∘ log)
      (zeroDensity F z) (Ioi z) z := by
    intro z hz
    have hz0 := ha.trans hz.1
    exact ((logBefore_convex F).hasDerivWithinAt_rightDeriv_of_mem_interior
      (hneg (Ioo_subset_Icc_self hz))).comp z (hasDerivAt_log hz0.ne').hasDerivWithinAt
        (fun _ ht ↦ log_lt_log hz0 ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab he hd
    (density_integrable F ha hb hab), Function.comp_apply,Function.comp_apply,
    logBefore,logBefore,exp_log (ha.trans_le hab),exp_log ha,before_diff F hab]

#print axioms logBefore_convex
#print axioms density_integral
end
end KiwiLean.P4e
