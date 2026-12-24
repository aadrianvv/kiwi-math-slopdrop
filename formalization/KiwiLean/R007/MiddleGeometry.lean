import KiwiLean.R007.MiddleFinish

/-! # The common area pins the two sides within a square-root window -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w d e k n : ℕ} {M Q : ℝ}

def baseline (M : ℝ) (d k : ℕ) :=
  ∑ i ∈ range d, cutW k i * target (cellSize M i) 1

def level (M : ℝ) (d : ℕ) :=
  (d:ℝ)^2/M + 2*baseline M d d

theorem target_range (hM : 0 < M) (i : ℕ) :
    0 ≤ target (cellSize M i) 1 ∧ target (cellSize M i) 1 ≤ 1 := by
  let z := cellSize M i
  have hp : 0 < z := by unfold z cellSize; positivity
  have he : target z 1 = z*geoMean (expSuccess z hp) := by
    simp only [target,geoMean,expSuccess,one_mul,sub_sub_cancel,mul_div_assoc]
  change 0 ≤ target z 1 ∧ target z 1 ≤ 1
  rw [he]
  exact scaled_geom_mean_le_one z hp

theorem base_mono (hM : 0 < M) (h : d ≤ e) (k : ℕ) :
    baseline M d k ≤ baseline M e k := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  exact fun i _ _ => mul_nonneg (by unfold cutW; positivity) (target_range hM _).1

theorem base_diff (hM : 0 < M) (hm : 0 < m) (_hd : m ≤ d) (he : m ≤ e)
    (k : ℕ) :
    baseline M d k - baseline M e k ≤ factor m k * |(d:ℝ)-e| := by
  rcases le_total d e with h|h
  · exact (sub_nonpos.mpr (base_mono hM h _)).trans (mul_nonneg (factor_nonneg _ _) (abs_nonneg _))
  have hr : range d \ range e = Ico e d := by ext i; simp; omega
  rw [baseline,baseline,←sum_sdiff_eq_sub (range_mono h),hr]
  have hu (i : ℕ) (hi : i ∈ Ico e d) :
      cutW k i * target (cellSize M i) 1 ≤ factor m k := by
    apply (mul_le_of_le_one_right (by unfold cutW; positivity) (target_range hM i).2).trans
    have hh := he.trans (mem_Ico.mp hi).1
    simpa only [Nat.add_sub_of_le hh] using upper_cut hm k (i-m)
  apply (sum_le_sum hu).trans_eq
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub h,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast h)),mul_comm]

theorem base_full (M : ℝ) (d : ℕ) :
    baseline M d d = ∑ i ∈ range d, target (cellSize M i) 1 := by
  apply sum_congr rfl
  intro i hi
  rw [cutW,min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast mem_range.mp hi)),one_mul]

theorem centered_cap (hM : 0 < M) (x : Fin d → ℕ) (k : ℕ) :
    (cappedMass k x:ℝ)/M = baseline M d k + effect M 0 x k := by
  have he := effect_cap hM x (fun _ => 0) k
  have hz : cappedMass k (fun _ : Fin d => 0) = 0 := by simp [cappedMass]
  rw [hz,Nat.cast_zero,sub_zero] at he
  have hh : effect M 0 (fun _ : Fin d => 0) k = -baseline M d k := by
    rw [baseline,←Fin.sum_univ_eq_sum_range]
    simp [effect,sum_neg_distrib]
  rw [hh] at he
  linarith

theorem area_eq (hM : 0 < M) (x : ArrayPair d) :
    (sizeOfArrays d x:ℝ)/M = level M d + net M x := by
  have he (z : Fin d → ℕ) : (arrayMass z:ℝ)/M = baseline M d d + effect M 0 z d := by
    have hh : arrayMass z = cappedMass d z := by
      apply sum_congr rfl
      intro i _
      rw [min_eq_right i.isLt]
    rw [hh,centered_cap hM]
  rw [sizeOfArrays,Nat.cast_add,Nat.cast_add,Nat.cast_pow,add_div,add_div,he,he,level,net]
  ring

theorem level_gap (hM : 0 < M) (h : d ≤ e) (hq : 1 ≤ Q) (hm : M ≤ Q*(e:ℝ)) :
    (e:ℝ)-d ≤ Q*(level M e - level M d) := by
  have hp : 0 < Q := zero_lt_one.trans_le hq
  have hh : baseline M d d ≤ baseline M e e := by
    rw [base_full,base_full]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => (target_range hM _).1)
  have he : (e:ℝ)-d ≤ Q*((e:ℝ)^2/M-(d:ℝ)^2/M) := by
    rw [←sub_div,←mul_div_assoc,le_div_iff₀ hM]
    have hl := sub_nonneg.mpr (show (d:ℝ) ≤ e by exact_mod_cast h)
    nlinarith only [mul_le_mul_of_nonneg_left hm hl,
      mul_nonneg (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) d)) hl]
  unfold level
  linarith only [he,mul_le_mul_of_nonneg_left hh hp.le]

theorem near_sides (hM : 0 < M) (hq : 1 ≤ Q) (h1 : M ≤ Q*(d:ℝ)) (h2 : M ≤ Q*(e:ℝ))
    {x : ArrayPair d} {y : ArrayPair e} {B : ℝ}
    (hx : |net M x| ≤ B) (hy : |net M y| ≤ B) (he : sizeOfArrays d x = sizeOfArrays e y) :
    |(d:ℝ)-e| ≤ Q*(2*B) := by
  have hh : level M d + net M x = level M e + net M y := by
    rw [←area_eq hM,←area_eq hM,he]
  have hp := zero_le_one.trans hq
  rcases le_total d e with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    apply le_trans (b:=(e:ℝ)-d) (le_of_eq (by ring))
    exact (level_gap hM h hq h2).trans (mul_le_mul_of_nonneg_left
      (by linarith [abs_le.mp hx,abs_le.mp hy]) hp)
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  exact (level_gap hM h hq h1).trans (mul_le_mul_of_nonneg_left
    (by linarith [abs_le.mp hx,abs_le.mp hy]) hp)

#print axioms near_sides
end KiwiLean.R007.Switch.Low.Middle
