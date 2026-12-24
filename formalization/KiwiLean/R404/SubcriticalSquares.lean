import KiwiLean.R404.ColumnExploration
import KiwiLean.R404.CriticalArmDecay
import KiwiLean.R404.NolinLengthGuard

/-! Sharp threshold for literal squares at every subcritical parameter.
Combining the integrated Russo formula with the column exploration needs
only vanishing critical one-arm probability. This proves attainment of
Nolin's first failed square, independently of any four-arm estimate. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Topology

private theorem mono_rect {p q : Bias} (pq : p ≤ q) (n : ℕ) :
    (siteLaw p).real (horizontalRect 0 0 n n) ≤ (siteLaw q).real (horizontalRect 0 0 n n) :=
  siteLaw_real_mono_of_increasing pq
    ((local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _))
    (upper_increasing (upper_horizontalRect 0 0 n n))

theorem subcritical_square_small {p : Bias} (pc : p < critical) {e : ℝ} (ep : 0 < e) :
    ∀ᶠ n : ℕ in atTop, (siteLaw p).real (horizontalRect 0 0 n n) < e := by
  let δ := (critical:ℝ) - (p:ℝ)
  have dp : 0 < δ := sub_pos.mpr pc
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / (δ*e))
  have Np : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have big := Nat.cast_pos.mp Np
  obtain ⟨r,rp,arm⟩ := critical_arm_decay (1 / ((N:ℝ)*9)) (by positivity)
  rw [← origin_fullPlaneArm_eq_radius rp] at arm
  have cap : 1 + (N:ℝ) * (9 * (siteLaw critical).real (fullPlaneArm 0 r)) ≤ 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)*9)).mp arm
    nlinarith only [this]
  filter_upwards [eventually_ge_atTop ((2*r+1)*N)] with n width
  have np : 0 < n := (Nat.mul_pos (Nat.succ_pos _) big).trans_le width
  let : Fintype (axisRectangle 0 0 n n) := (axisRectangle_finite 0 0 n n).fintype
  obtain ⟨q,hq,russo⟩ := rectRusso_ordered n n p critical pc
  rw [critical_square_crossing_half np] at russo
  have pq : p ≤ q := hq.1.le
  have qc : q ≤ critical := hq.2.le
  let m := (siteLaw q).real (horizontalRect 0 0 n n)
  have half : m ≤ 1/2 := (mono_rect qc n).trans_eq (critical_square_crossing_half np)
  let sum := ∑ i : axisRectangle 0 0 n n, rectPivotalProbability q n n i.val
  have nn : 0 ≤ sum := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have bound : (N:ℝ) * (m * (1-m)) ≤ 2 * sum :=
    (column_pivotal_bound (w:=n) (h:=n) qc big r width).trans
      (mul_le_mul_of_nonneg_right cap nn)
  have top : δ * sum ≤ 1/2 := russo.symm.le.trans (sub_le_self _ measureReal_nonneg)
  by_contra! h
  have em : e ≤ m := h.trans (mono_rect pq n)
  have bound' : (N:ℝ) * (e * (1/2)) ≤ 2 * sum := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul em (by linarith : 1/2 ≤ 1-m)
      (by norm_num) (ep.le.trans em)) Np.le).trans bound
  have lower := (div_lt_iff₀ (mul_pos dp ep)).mp hN
  nlinarith only [mul_le_mul_of_nonneg_left bound' dp.le,top,lower]

theorem subcritical_square_tendsto_zero {p : Bias} (pc : p < critical) :
    Tendsto (fun n : ℕ => (siteLaw p).real (horizontalRect 0 0 n n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun e ep => ?_
  filter_upwards [subcritical_square_small pc ep] with n small
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]

theorem first_square_exists {e : ℝ} (ep : 0 < e) (p : Bias) (off : p ≠ critical) :
    ∃ n, Nolin.below e p n := by
  have nonzero : (p:ℝ) ≠ 1/2 := fun h => off (Subtype.ext h)
  have less : Nolin.minority p < critical := by
    change (Nolin.minority p:ℝ) < 1/2
    rw [Nolin.minority_formula]
    exact sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr nonzero))
  obtain ⟨n,h,hn⟩ := ((subcritical_square_small less ep).and (eventually_gt_atTop 0)).exists
  exact ⟨n,hn,h.le⟩

theorem nolinLength_attained {e : ℝ} (ep : 0 < e) {p : Bias} (off : p ≠ critical) :
    0 < nolinLength e p ∧ (siteLaw (minority p)).real
      (relaxedHorizontal 0 0 (nolinLength e p) (nolinLength e p)) ≤ e := by
  obtain ⟨n,_,low⟩ := first_square_exists ep p off
  apply Nat.sInf_mem (s := {k : ℕ | 0 < k ∧
    (siteLaw (minority p)).real (relaxedHorizontal 0 0 k k) ≤ e})
  refine ⟨n+2,by omega,?_⟩
  rw [relaxed_square_padded,minority_eq_nolin]
  exact low

#print axioms subcritical_square_tendsto_zero
#print axioms first_square_exists
#print axioms nolinLength_attained
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
