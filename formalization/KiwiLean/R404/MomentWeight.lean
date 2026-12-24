import KiwiLean.R404.MomentCharge

/-! # The multiplicative weight for thinning one scale -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real ArmMenger

def kernel (i j : Site) := shellDistance i j ^ (-(5/4:ℝ))

def cost (t : ℕ) (rank : Site → ℕ) (A : Finset Site) (i : Site) :=
  (t:ℝ)^(-(5/4:ℝ)) + ∑ j ∈ A, if rank j < rank i then kernel i j else 0

def allowance (t : ℕ) (rank : Site → ℕ) (A : Finset Site) (h : Site → ℕ) (i : Site) :=
  ((h i:ℝ)+1)^(5/4:ℝ) * cost t rank A i

def overhead (K : ℝ) := K*8^(5/4:ℝ)*19^(5/4:ℝ)

def budget (K : ℝ) := overhead K ^ (33^2:ℕ)

theorem overhead_one {K : ℝ} (k1 : 1 ≤ K) : 1 ≤ overhead K := by
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le k1
    (one_le_rpow (by norm_num) (by norm_num))) (one_le_rpow (by norm_num) (by norm_num))

theorem budget_one {K : ℝ} (k1 : 1 ≤ K) : 1 ≤ budget K := one_le_pow₀ (overhead_one k1)

theorem kernel_nn (i j : Site) : 0 ≤ kernel i j := by unfold kernel shellDistance;positivity

theorem cost_nn (t : ℕ) (rank : Site → ℕ) (A : Finset Site) (i : Site) :
    0 ≤ cost t rank A i := add_nonneg (by positivity)
  (Finset.sum_nonneg fun j _ => ite_nonneg (kernel_nn i j) le_rfl)

theorem allowance_nn (t : ℕ) (rank : Site → ℕ) (A : Finset Site) (h : Site → ℕ) (i : Site) :
    0 ≤ allowance t rank A h i := mul_nonneg (by positivity) (cost_nn ..)

theorem cost_mono (t : ℕ) (rank : Site → ℕ) {A B : Finset Site} (sub : B ⊆ A) (i : Site) :
    cost t rank B i ≤ cost t rank A i :=
  add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg sub fun j _ _ =>
    ite_nonneg (kernel_nn i j) le_rfl)

theorem covers_dist {t d : ℕ} (dp : 1 ≤ d) {rank : Site → ℕ} {A : Finset Site} {i : Site}
    (close : ∃ j ∈ A, rank j < rank i ∧ latticeDist i j ≤ 2*d) :
    (d:ℝ)^(-(5/4:ℝ)) ≤ 19^(5/4:ℝ) * cost t rank A i := by
  obtain ⟨j,hj,lt,near⟩ := close
  have one : kernel i j ≤ cost t rank A i := by
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have step := Finset.single_le_sum (s:=A)
      (f:=fun k => if rank k < rank i then kernel i k else 0)
      (fun k _ => ite_nonneg (kernel_nn i k) le_rfl) hj
    rwa [ite_eq_left lt] at step
  apply le_trans _ (mul_le_mul_of_nonneg_left one (by positivity))
  have small : shellDistance i j ≤ 19*(d:ℝ) := by
    unfold shellDistance
    exact_mod_cast (show 1+latticeDist i j ≤ 19*d by omega)
  have pos : 0 < shellDistance i j := by unfold shellDistance;positivity
  have eq : 19^(5/4:ℝ) * (19*(d:ℝ))^(-(5/4:ℝ)) = (d:ℝ)^(-(5/4:ℝ)) := by
    rw [mul_rpow (by norm_num) (Nat.cast_nonneg _),← mul_assoc,← rpow_add (by norm_num),
      add_neg_cancel,rpow_zero,one_mul]
  exact eq.symm.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos pos small (by norm_num)) (by positivity))

theorem remove_charge {K : ℝ} (k1 : 1 ≤ K) {d t : ℕ} {rank : Site → ℕ} {A : Finset Site}
    (h : Site → ℕ) {i : Site}
    (bd : (d:ℝ)^(-(5/4:ℝ)) ≤ 19^(5/4:ℝ) * cost t rank A i) :
    charge K d h i ≤ overhead K * allowance t rank A h i := by
  have kp := zero_lt_one.trans_le k1
  unfold charge allowance overhead
  exact (mul_le_mul_of_nonneg_left bd (by positivity)).trans_eq (by ring)

theorem keep_charge {K : ℝ} (k1 : 1 ≤ K) {d : ℕ} (dp : 1 ≤ d) (t : ℕ)
    (rank : Site → ℕ) {A B : Finset Site} (sub : B ⊆ A) (h : Site → ℕ)
    {i : Site} (hi : i ∈ Near A B d) :
    charge K d h i * allowance t rank B (update A B d h) i ≤
      overhead K * allowance t rank A h i := by
  have kp := zero_lt_one.trans_le k1
  have pos : 0 < (d:ℝ) := by exact_mod_cast dp
  have size : (↑(update A B d h i):ℝ)+1 ≤ 19*d := by
    rw [update,ite_eq_left hi]
    exact_mod_cast (show 18*d+1 ≤ 19*d by omega)
  have ratio : (d:ℝ)^(-(5/4:ℝ))*((↑(update A B d h i):ℝ)+1)^(5/4:ℝ) ≤ 19^(5/4:ℝ) := by
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) size
      (by norm_num : (0:ℝ) ≤ 5/4)) (by positivity)).trans_eq
    rw [mul_rpow (by norm_num) pos.le,mul_left_comm,← rpow_add pos,neg_add_cancel,rpow_zero,mul_one]
  unfold charge allowance overhead
  calc
    _ = K*8^(5/4:ℝ) * ((h i:ℝ)+1)^(5/4:ℝ) * ((d:ℝ)^(-(5/4:ℝ))*
        ((↑(update A B d h i):ℝ)+1)^(5/4:ℝ)*cost t rank B i) := by ring
    _ ≤ K*8^(5/4:ℝ) * ((h i:ℝ)+1)^(5/4:ℝ) * (19^(5/4:ℝ)*cost t rank A i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ratio (cost_mono t rank sub i) (cost_nn ..)
        (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms keep_charge
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
