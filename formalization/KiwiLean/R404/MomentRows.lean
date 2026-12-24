import KiwiLean.R404.MomentAppend

/-! # Row sums of the insertion cost, including truncated rows -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real

def capacity (t D : ℕ) := (2*(D:ℝ)+1)^2 * (t:ℝ)^(-(5/4:ℝ)) +
  4 * (radial+9) * (D:ℝ)^(3/4:ℝ)

theorem capacity_nn (t D : ℕ) : 0 ≤ capacity t D := by
  have := radial_pos
  unfold capacity
  positivity

theorem row_kernel {W : Finset Site} {z : Site} {D : ℕ} (dp : 1 ≤ D)
    (sub : ∀ i ∈ W, latticeDist z i ≤ D) (j : Site) :
    (∑ i ∈ W, kernel i j) ≤ 4 * (radial+9) * (D:ℝ)^(3/4:ℝ) := by
  have pos := radial_pos
  have dp' : 0 < (D:ℝ) := by exact_mod_cast dp
  by_cases near : latticeDist z j ≤ 2*D
  · have full : ∀ i ∈ W, latticeDist j i ≤ 3*D := by
      intro i hi
      have tri := latticeDist_triangle j z i
      rw [latticeDist_comm j z] at tri
      have := sub i hi
      omega
    apply (sum_kernel (by omega : 1 ≤ 3*D) full).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) dp'.le,← mul_assoc]
    have three : (3:ℝ)^(3/4:ℝ) ≤ 3 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have bound (i) (hi : i ∈ W) : kernel i j ≤ (D:ℝ)^(-(5/4:ℝ)) := by
    have d : D ≤ latticeDist i j := by
      have := sub i hi
      have := latticeDist_triangle z i j
      omega
    exact rpow_le_rpow_of_nonpos dp' ((Nat.cast_le.mpr d).trans
      (le_add_of_nonneg_left zero_le_one)) (by norm_num)
  have size := Set.ncard_le_ncard (show (W:Set Site) ⊆ boxAround z D from fun i hi => sub i hi)
    (finite_boxAround _ _)
  rw [Set.ncard_coe_finset,ncard_boxAround] at size
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast dp
  have c : (W.card:ℝ) ≤ 9 * (D:ℝ)^2 := by
    refine le_trans (show (W.card:ℝ) ≤ (2*(D:ℝ)+1)^2 by exact_mod_cast size) ?_
    have pow := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(D:ℝ)+1)
      (by linarith : 2*(D:ℝ)+1 ≤ 3*D) 2
    nlinarith only [pow]
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right c (by positivity)).trans
  rw [mul_assoc,← Real.rpow_two,← rpow_add dp',show (2+ -(5/4):ℝ)=3/4 by norm_num]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem row_total {W : Finset Site} {z : Site} {D : ℕ} (dp : 1 ≤ D)
    (sub : ∀ i ∈ W, latticeDist z i ≤ D) (t : ℕ) (A : Finset Site) {m : ℕ}
    (size : A.card ≤ m) :
    (∑ i ∈ W, step t A i) ≤ ((m:ℝ)+1) * capacity t D := by
  have card := Set.ncard_le_ncard (show (W:Set Site) ⊆ boxAround z D from fun i hi => sub i hi)
    (finite_boxAround _ _)
  rw [Set.ncard_coe_finset,ncard_boxAround] at card
  have c : (W.card:ℝ) ≤ (2*(D:ℝ)+1)^2 := by exact_mod_cast card
  have pos := radial_pos
  unfold step
  rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_const,nsmul_eq_mul]
  have bound := Finset.sum_le_sum (s:=A) fun j _ => row_kernel dp sub j
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  apply (add_le_add (mul_le_mul_of_nonneg_right c (by positivity)) bound).trans
  rw [add_mul,one_mul]
  exact (add_comm _ _).le.trans (add_le_add
    (mul_le_mul (Nat.cast_le.mpr size) (le_add_of_nonneg_left (by positivity))
      (by positivity) (by positivity)) (le_add_of_nonneg_right (by positivity)))

def close (A : Finset Site) (r : ℕ) (i : Site) := ∃ j ∈ A, latticeDist j i ≤ r

theorem row_near (W A : Finset Site) {r : ℕ} (rp : 1 ≤ r) (t : ℕ) {m : ℕ}
    (size : A.card ≤ m) :
    (∑ i ∈ W.filter (close A r), step t A i) ≤ m * (((m:ℝ)+1) * capacity t r) := by
  let G := fun j => W.filter (fun i => latticeDist j i ≤ r)
  have bound (j) (_ : j ∈ A) := row_total (W:=G j) (z:=j) rp
    (fun _ h => (Finset.mem_filter.mp h).2) t A size
  have le : (∑ i ∈ W.filter (close A r), step t A i) ≤ ∑ j ∈ A, ∑ i ∈ G j, step t A i := by
    simp only [G,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    have nn (j) (_ : j ∈ A) : 0 ≤ if latticeDist j i ≤ r then step t A i else 0 :=
      ite_nonneg (step_nn ..) le_rfl
    split
    · next near =>
      obtain ⟨j,hj,h⟩ := near
      simpa only [ite_eq_left h] using Finset.single_le_sum nn hj
    exact Finset.sum_nonneg nn
  apply le.trans
  apply (Finset.sum_le_sum bound).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size)
    (mul_nonneg (by positivity) (capacity_nn ..))

#print axioms row_total
#print axioms row_near
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
