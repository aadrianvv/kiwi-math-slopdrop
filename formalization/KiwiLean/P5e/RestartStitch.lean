import KiwiLean.P5e.RestartPath

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

/-- Unit intervals concatenate at their common endpoint, even for
input functions that need not start at the origin. -/
def part (w : Tape) (i : ℕ) (s : ℝ) :=
  w i (Set.projIcc (0:ℝ) 1 zero_le_one (s-i)) - w i 0

def raw (w : Tape) (s : ℝ) := ∑ i ∈ Finset.range ⌈s⌉₊, part w i s

theorem raw_eq (w : Tape) {s : ℝ} {n : ℕ} (h : s ≤ n) :
    raw w s = ∑ i ∈ Finset.range n, part w i s := by
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr h)) ?_
  intro i _ hi
  have he : s ≤ i := Nat.ceil_le.mp (le_of_not_gt (fun hl => hi (Finset.mem_range.mpr hl)))
  unfold part
  rw [Set.projIcc_of_le_left _ (sub_nonpos.mpr he)]
  exact sub_self _

theorem raw_continuous (w : Tape) : Continuous (raw w) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨n,hn⟩ := exists_nat_gt s
  have hc : Continuous (fun t => ∑ i ∈ Finset.range n, part w i t) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((w i).continuous.comp
      (continuous_projIcc.comp (continuous_id.sub continuous_const))).sub continuous_const
  exact hc.continuousAt.congr ((gt_mem_nhds hn).mono fun _ ht => (raw_eq w ht.le).symm)

def stitch (w : Tape) : Path where
  toFun t := raw w t
  continuous_toFun := (raw_continuous w).comp continuous_subtype_val

theorem stitch_meas : Measurable stitch := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable (fun w : Tape => raw w s)
  unfold raw
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h (u : ↥unitInterval) : Measurable (fun w : Tape => w i u) :=
    (continuous_eval_const u).measurable.comp (measurable_pi_apply i)
  exact (h (Set.projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)-i))).sub (h 0)

@[simp] theorem stitch_zero (w : Tape) : stitch w 0 = 0 := by
  change raw w (0:ℝ) = 0
  simp [raw]

theorem stitch_cell (w : Tape) (k : ℕ) (u : ↥unitInterval) :
    stitch w (k+time u) =
      (∑ i ∈ Finset.range k, (w i 1 - w i 0)) + (w k u - w k 0) := by
  change raw w ((k + time u : ℝ≥0):ℝ) = _
  rw [NNReal.coe_add,NNReal.coe_natCast,time_coe,
    raw_eq w (n := k+1) (by rw [Nat.cast_add_one]; exact add_le_add le_rfl u.property.2),
    Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have he : (i:ℝ) + 1 ≤ k := by
      exact_mod_cast (show i + 1 ≤ k from Finset.mem_range.mp hi)
    unfold part
    rw [Set.projIcc_of_right_le _ (by linarith [u.property.1])]
    rfl
  · unfold part
    rw [add_sub_cancel_left,Set.projIcc_val]

@[simp] theorem cut_stitch (w : Tape) (k : ℕ) (u : ↥unitInterval) :
    cut (stitch w) k u = w k u - w k 0 := by
  have hs := stitch_cell w k 0
  simp only [time_zero,add_zero,sub_self] at hs
  change stitch w (k+time u) - stitch w k = _
  rw [stitch_cell,hs,add_sub_cancel_left]

theorem stitch_past {k : ℕ} {w v : Tape} (h : ∀ i < k, w i = v i) :
    Agree k (stitch w) (stitch v) := by
  intro t ht
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast ht
  change raw w t = raw v t
  rw [raw_eq w ht',raw_eq v ht']
  exact Finset.sum_congr rfl fun i hi => by rw [part,part,h i (Finset.mem_range.mp hi)]

theorem shift_stitch (w : Tape) (k : ℕ) :
    shift (stitch w) k = stitch (fun i => w (k+i)) := by
  refine path_ext (by simp) fun i => ?_
  apply ContinuousMap.ext
  intro u
  rw [cut_stitch]
  change shift (stitch w) k (i+time u) - shift (stitch w) k i = _
  rw [shift_apply,shift_apply,sub_sub_sub_cancel_right,← add_assoc,← Nat.cast_add]
  exact cut_stitch w (k+i) u

end
end KiwiLean.P5e.Restart
