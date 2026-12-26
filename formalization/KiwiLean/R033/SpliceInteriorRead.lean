import KiwiLean.R033.SpliceClockSign
import KiwiLean.R033.DyadInteriorWords
import KiwiLean.R033.MiddleReflection

/-! Separating the untouched middle and both cropped interiors of a
two-ended replacement. The estimates use the literal dyadic lengths,
including a possible partial last row. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

theorem interior_three_piece {n H h : ℕ} (cut : 2*h ≤ n) (hh : H ≤ h)
    (u v m : ℕ → ℝ) (x : ℝ) :
    interiorRead n H (threePiece n h u v m) x =
      (∑ j ∈ Finset.Ico H h, u j * x^j) + interiorRead n h m x +
      (∑ j ∈ Finset.Ico H h, v j * x^(n-j)) := by
  let w := threePiece n h u v m
  have E := (split_raw_words (show 2*H ≤ n by omega) w x).symm.trans
    (split_prefix_words cut u v m x)
  have L : (kac H w).eval x = (kac H u).eval x := by
    rw [kac_eval,kac_eval]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [w,threePiece,ite_eq_left ((mem_range.mp hj).trans_le hh)]
  have R : reflectedEnd n H (fun j => w (n-j)) x = reflectedEnd n H v x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have b := (mem_range.mp hj).trans_le hh
    simp only [w,threePiece,ite_eq_right (show ¬ n-j<h by omega),
      Nat.sub_sub_self (show j≤n by omega),ite_eq_left b]
  rw [L,R] at E
  simp only [kac_eval,reflectedEnd] at E
  rw [Finset.sum_Ico_eq_sub _ hh,Finset.sum_Ico_eq_sub _ hh]
  change interiorRead n H w x = _
  linarith only [E]

theorem splice_middle_cost (n L : ℕ) (m : ℕ → ℝ) {x : ℝ} (xu : |x| ≤ 1)
    (cap : |x|^(2*L) ≤ 1/2) :
    let h := 2*(n/4)
    |interiorRead n h m x| ≤ 4 * evenMass L |x| * middleMark n (((h:ℝ)+1)^2) m := by
  intro h
  have mn := even_mass_cutoff (abs_nonneg x) xu cap
  have loc := geometric_location_price (abs_nonneg x) xu h
  have top : |x|^h ≤ 4*evenMass L |x| / ((h:ℝ)+1) := by
    have d := mul_le_mul_of_nonneg_right mn (pow_nonneg (abs_nonneg x) h)
    have c := mul_le_mul_of_nonneg_right loc (evenMass_nonneg L |x|)
    apply le_trans _ (le_of_eq (show 4*(1/((h:ℝ)+1)*evenMass L |x|) =
      4*evenMass L |x| / ((h:ℝ)+1) by ring))
    linarith only [d,c]
  unfold middleMark
  rw [Real.sqrt_sq (by positivity),←mul_div_assoc,mul_comm (4*_),mul_div_assoc,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one (abs_nonneg x) xu (Finset.mem_Icc.mp hj).1).trans top) (abs_nonneg _)

theorem splice_direct_cost {J h L : ℕ} (jh : firstDyadSite J ≤ h) (jn : J ≤ prefixCover h)
    {s : ℝ} (sg : s^2=1) (u : ℕ → ℝ) {x : ℝ} (xp : 0 ≤ x) (xu : x ≤ 1)
    (cap : x^(2*L) ≤ 1/2) :
    |∑ j ∈ Finset.Ico (firstDyadSite J) h, u j * (s*x)^j| ≤
      4 * evenMass L x * ∑ i ∈ Finset.Ico J (prefixCover h), cutRun s u i / (2:ℝ)^i := by
  rw [dyad_interval_partition _ J _ h jn jh (prefixCover_large h),Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (cropped_own_cost s sg u i (clippedLength h i) L (min_le_left ..) xp xu cap).trans_eq
    (by ring)

theorem splice_opposite_cost {n J h L : ℕ} (even : Even n) (cut : 2*h ≤ n)
    (jh : firstDyadSite J ≤ h) (jn : J ≤ prefixCover h)
    {s : ℝ} (sg : s^2=1) (v : ℕ → ℝ) {x : ℝ} (xp : 0 ≤ x) (xu : x ≤ 1)
    (cap : x^(2*L) ≤ 1/2) :
    |∑ j ∈ Finset.Ico (firstDyadSite J) h, v j * (s*x)^(n-j)| ≤
      16 * evenMass L x * ((∑ i ∈ range (prefixCover h), cutRun s v i) /
        (2:ℝ)^(prefixCover h)) := by
  rw [dyad_interval_partition _ J _ h jn jh (prefixCover_large h),Finset.sum_div,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have nonneg (i : ℕ) : 0 ≤ 16 * evenMass L x * (cutRun s v i / (2:ℝ)^(prefixCover h)) :=
    mul_nonneg (mul_nonneg (by norm_num) (evenMass_nonneg ..))
      (div_nonneg (runAbs_nonneg ..) (by positivity))
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico J (prefixCover h) ⊆ range (prefixCover h) from
      fun _ hi => mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => nonneg i))
  refine Finset.sum_le_sum fun i hi => ?_
  have a := prefixCover_min (Finset.mem_Ico.mp hi).2
  have b : firstDyadSite i + clippedLength h i ≤ h := by unfold clippedLength; omega
  exact (cropped_opposite_cost even cut s sg v i (clippedLength h i) L
    (min_le_left ..) b xp xu cap).trans_eq (by ring)

#print axioms interior_three_piece
#print axioms splice_middle_cost
#print axioms splice_opposite_cost
end KiwiLean.R033
