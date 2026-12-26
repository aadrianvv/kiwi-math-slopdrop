import KiwiLean.R033.ReversePhysicalProduct
import KiwiLean.R033.SignedHistoryEvent

/-! Independent physical Brownian windows in descending order. Cropping
at the low-frequency end allows any real lower cutoff. Additional slabs
below the cutoff are identically zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reverseLevel (l s : ℝ) (i : ℕ) := exp (max l (reverseClock s i))

theorem reverseClock_strictAnti (s : ℝ) : StrictAnti (reverseClock s) :=
  strictAnti_nat_of_succ_lt (reverseClock_step s)

theorem reverseLevel_pos (l s : ℝ) (i : ℕ) : 0 < reverseLevel l s i := exp_pos _

theorem reverseLevel_anti (l s : ℝ) : Antitone (reverseLevel l s) :=
  fun _ _ h => exp_le_exp.mpr (max_le_max le_rfl ((reverseClock_strictAnti s).antitone h))

theorem reverseLevel_cap (l s : ℝ) (i : ℕ) :
    reverseLevel l s i ≤ reverseLevel l s (i+1) + reverseLevel l s (i+1) := by
  rw [← two_mul,reverseLevel,reverseLevel,← exp_log (by norm_num : (0:ℝ) < 2),← exp_add]
  apply exp_le_exp.mpr
  have lp := log_pos (by norm_num : (1:ℝ) < 2)
  apply max_le
  · exact (le_max_left ..).trans (le_add_of_nonneg_left lp.le)
  · refine (show reverseClock s i = log 2 + reverseClock s (i+1) by
      unfold reverseClock; push_cast; ring).trans_le ?_
    exact add_le_add_right (le_max_right ..) _

def reverseSlab (F : FBM.{0} (1/2)) (l s : ℝ) (i : ℕ) :
    PathLaw (windowKernel (reverseLevel l s (i+1)) (reverseLevel l s i)) :=
  clipBrownWindow F (reverseLevel_pos ..) (reverseLevel_anti l s (Nat.le_succ i))

def reverseWindowMeasure (F : FBM.{0} (1/2)) (K : ℕ) : Measure (Fin K → F.Ω) :=
  Measure.pi (fun _ : Fin K => F.μ)

instance (F : FBM.{0} (1/2)) (K : ℕ) : IsProbabilityMeasure (reverseWindowMeasure F K) :=
  by unfold reverseWindowMeasure; infer_instance

def reverseWindowHistory (F : FBM.{0} (1/2)) (l s : ℝ) (K : ℕ) (w : Fin K → F.Ω) :
    ReverseHistory := fun j =>
  ∑ i : Fin K, if j ≤ i.val then (reverseSlab F l s i.val).path (w i) else 0

def reverseWindowEvent (F : FBM.{0} (1/2)) (l s : ℝ) (K : ℕ) (f : ℝ → ℝ) :
    Set (Fin K → F.Ω) :=
  reverseWindowHistory F l s K ⁻¹' historyTest (Icc l s) f

theorem reverseWindowHistory_meas (F : FBM.{0} (1/2)) (l s : ℝ) (K : ℕ) :
    Measurable (reverseWindowHistory F l s K) := by
  apply Measurable.of_eval
  intro j
  unfold reverseWindowHistory
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : j ≤ i.val
  · simp only [ite_eq_left h]
    exact (reverseSlab F l s i.val).path_meas.comp (measurable_pi_apply i)
  · simp only [ite_eq_right h]; exact measurable_const

theorem reverseWindowEvent_meas (F : FBM.{0} (1/2)) (l s : ℝ) (K : ℕ) (f : ℝ → ℝ) :
    MeasurableSet (reverseWindowEvent F l s K f) :=
  reverseWindowHistory_meas F l s K (historyTest_meas ..)

theorem reverseWindowHistory_zero (F : FBM.{0} (1/2)) (l s : ℝ) (K : ℕ)
    (w : Fin K → F.Ω) (t : ℝ) :
    reverseWindowHistory F l s K w 0 t = ∑ i : Fin K, (reverseSlab F l s i.val).X t (w i) := by
  simp only [reverseWindowHistory,Nat.zero_le,ite_true,ContinuousMap.sum_apply]
  rfl

theorem reverseWindowHistory_row (F : FBM.{0} (1/2)) (l s : ℝ) {K : ℕ}
    (w : Fin K → F.Ω) (i : Fin K) :
    reverseRows (reverseWindowHistory F l s K w) i.val = (reverseSlab F l s i.val).path (w i) := by
  rw [reverseRows,reverseWindowHistory,reverseWindowHistory,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have ne : j.val ≠ i.val := mt Fin.ext hj
    rcases lt_or_gt_of_ne ne with a|a
    · simp [not_le.mpr a,not_le.mpr (a.trans (Nat.lt_succ_self _))]
    · simp [a.le,show i.val+1 ≤ j.val from a]
  · simp

#print axioms reverseWindowHistory_row
end KiwiLean.R033
