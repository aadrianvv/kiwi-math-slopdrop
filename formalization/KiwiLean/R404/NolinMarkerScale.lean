import KiwiLean.R404.Dec24ReferenceRectangleNear
import KiwiLean.R404.SubcriticalSquares
import KiwiLean.R404.Dec24ExactOneMarker

/-! Compare every positive square threshold to one with an exponential
crossing bound. This controls the upper end of each one-arm comparison
range. The uncoloured root is restored on exactly the preceding layer. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter KiwiLean.R398.Arm

theorem length_multiple_of_decay {ε B b : ℝ} (ep : 0 < ε)
    (decay : PublishedMinorityRectangle ε B b) (Bp : 0 < B) (bp : 0 < b)
    {e : ℝ} (pe : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Bias, (p:ℝ) ≠ 1/2 → nolinLength e p ≤ m * nolinLength ε p := by
  obtain ⟨m,hi⟩ := exists_nat_gt (max 1 (-Real.log (e/B) / b))
  have m1 : 1 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hi)
  have tail : B * Real.exp (-(b*(m:ℝ))) ≤ e := by
    rw [mul_comm,← le_div_iff₀ Bp,← Real.le_log_iff_exp_le (div_pos pe Bp)]
    linarith only [(div_lt_iff₀ bp).mp (lt_of_le_of_lt (le_max_right _ _) hi)]
  refine ⟨m,by omega,?_⟩
  intro p off
  have below : (minority p:ℝ) < 1/2 := by
    rw [minority_eq_nolin,Nolin.minority_formula]
    exact sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr off))
  have len : nolinLength ε (minority p) = nolinLength ε p := by
    unfold nolinLength
    rw [show minority (minority p) = minority p from ite_eq_left below]
  have np := (nolinLength_attained ep (p:=p) (fun h => off (congrArg Subtype.val h))).1
  let n := m * nolinLength ε p
  have big : 2 ≤ n := m1.trans_le (Nat.le_mul_of_pos_right _ np)
  have rect := decay (minority p) below n big
  have cancel : (n:ℝ)/(nolinLength ε p:ℝ) = m := by
    rw [show n = m * nolinLength ε p from rfl, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr np.ne')]
  rw [len,cancel,← core_eq big] at rect
  apply Nat.sInf_le
  refine ⟨show 0 < n by omega,?_⟩
  change (siteLaw (minority p)).real (relaxedHorizontal 0 0 n n) ≤ e
  rw [← core_eq big]
  exact (measureReal_mono (core_subslab big le_rfl le_rfl (by omega : n ≤ 20*n))).trans
    (rect.trans tail)

theorem one_marker_of_same_power {n : ℕ} (np : 0 < n) {p : Bias} (near : 1/4 ≤ (p:ℝ))
    {k U t : ℝ} (kp : 0 < k) (Up : 0 < U)
    (h : k*t ≤ (siteLaw p).real (fullPlaneArm 0 n) ∧ (siteLaw p).real (fullPlaneArm 0 n) ≤ U*t)
    (c : k*t ≤ (siteLaw critical).real (fullPlaneArm 0 n) ∧
      (siteLaw critical).real (fullPlaneArm 0 n) ≤ U*t) :
    k/(2*U) * (siteLaw critical).real (oneMarker (n+1)) ≤ (siteLaw p).real (oneMarker (n+1)) ∧
      (siteLaw p).real (oneMarker (n+1)) ≤ 2*U/k * (siteLaw critical).real (oneMarker (n+1)) := by
  rw [exact_origin_factor p np] at h
  rw [exact_origin_factor critical np, show (critical:ℝ) = 1/2 from rfl] at c
  have nn : 0 ≤ (siteLaw p).real (oneMarker (n+1)) := measureReal_nonneg
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left c.2 kp.le,
      mul_le_mul_of_nonneg_left (h.1.trans (mul_le_of_le_one_left nn p.2.2)) Up.le]
  · rw [div_mul_eq_mul_div,le_div_iff₀ kp]
    have low := (mul_le_mul_of_nonneg_right near nn).trans h.2
    nlinarith only [mul_le_mul_of_nonneg_left c.1 Up.le,mul_le_mul_of_nonneg_left low kp.le]

#print axioms length_multiple_of_decay
#print axioms one_marker_of_same_power
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
