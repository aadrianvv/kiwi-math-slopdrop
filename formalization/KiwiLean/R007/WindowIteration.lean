import KiwiLean.R007.WindowTest

/-! # Simultaneous sparse tests for every conjugate-dominated partition

At each stage the next sign test contracts the surviving count by
23/24 up to an additive error. We track discarded valid partitions
separately so these errors only accumulate linearly.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

private theorem lost_count {C L : ℝ} {n J D K R : ℕ} (hc : 0 < C) (h : PriceAt n C)
    (hj : 0 < J) (hk : K = (D+1)*J^3) (hr : 0 < R) (hd : (D+K)^2 ≤ (D+1)*R)
    (hl : 0 < L) (he : 4*(J:ℝ)^2*L^2 = K * temperature n^2) :
    (J:ℝ) * testCount (n:=n) (fun u b => survives u b ∧ ¬passes (windowW D (D+K) R) L u b) ≤
      16 * layerSum * C * totalCount n := by
  let w (i : ℕ) := cutW (D+K) i - windowW D (D+K) R i
  have hp := partCount_pos n
  have h0 := layerSum_nonneg
  have hu := (steps_sq hc h w).trans (mul_le_mul_of_nonneg_right
    (outside_sq (D+K) D R n.sqrt hr hd) (by positivity))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hl)
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ((missed_sq hl).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))) (Nat.cast_nonneg J)).trans
  rw [hk] at he
  push_cast at he
  have hj' : (0:ℝ) < J := by positivity
  have ht : 4*L^2 = (D+1:ℝ)*J*temperature n^2 := by
    apply mul_left_cancel₀ (sq_pos_of_pos hj').ne'
    linear_combination he
  unfold totalCount
  exact le_of_eq (by linear_combination -4 * layerSum * C * partCount n * (2:ℝ)^n.sqrt * ht)

theorem testCount_true (n : ℕ) : testCount (n:=n) (fun _ _ => True) = totalCount n := by
  simp [testCount,yes,totalCount,Bits]
  simpa using area_count_eq n

private theorem discard {n : ℕ} (E F : Test n) :
    testCount (n:=n) (fun u b => survives u b ∧ ¬(E u b ∧ F u b)) ≤
      testCount (n:=n) (fun u b => survives u b ∧ ¬E u b) +
      testCount (n:=n) (fun u b => survives u b ∧ ¬F u b) := by
  unfold testCount
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  by_cases h : E u b
  · rw [yes_false (show ¬(survives u b ∧ ¬E u b) from fun g => g.2 h),zero_add]
    exact yes_mono (fun g => ⟨g.1,fun k => g.2 ⟨h,k⟩⟩)
  exact (yes_mono (fun g => ⟨g.1,h⟩)).trans (le_add_of_nonneg_right (yes_nonneg _))

def reach (J m : ℕ) := (J^3+1)^(2*m) - 1
theorem reach_succ (J m : ℕ) : reach J (m+1) + 1 = (reach J m+1)*(J^3+1)^2 := by
  unfold reach
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega)),
    Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by omega)),mul_add,mul_one,pow_add]

theorem totalCount_pos (n : ℕ) : 0 < totalCount n :=
  mul_pos (partCount_pos _) (by positivity)

theorem window_tests {C : ℝ} {n J : ℕ} (hc : 0 < C) (h : PriceAt n C) (hj : 0 < J)
    (m : ℕ) (hd : reach J m ≤ n.sqrt)
    (ht : ((2*reach J m+1+(reach J m+1)*J:ℕ):ℝ) ≤ temperature n) :
    ∃ E : Test n, (∀ u, Reads (reach J m) (E u)) ∧
      (J:ℝ) * testCount E ≤ (J*(23/24:ℝ)^m + m*(3*C*exp 2)) * totalCount n ∧
      (J:ℝ) * testCount (fun u b => survives u b ∧ ¬E u b) ≤
        m*(16*layerSum*C)*totalCount n := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => True,fun _ _ _ _ => Iff.rfl,?_,?_⟩
    · simp [testCount_true]
    simp [testCount,yes]
  | succ m ih =>
    let D := reach J m
    let R := reach J (m+1)
    let K := (D+1)*J^3
    have hk : 0 < K := by unfold K; positivity
    have hr : R+1 = (D+1)*(J^3+1)^2 := reach_succ J m
    have hr' : R+1 = (D+K+1)*(J^3+1) := by rw [hr]; unfold K; ring
    have h1 : D+K ≤ R := by nlinarith only [hr',Nat.zero_le ((D+K+1)*J^3)]
    have h2 : (D+K)^2 ≤ (D+1)*R := by
      have hh : (D+K+1)^2 = (D+1)*(R+1) := by
        rw [hr]; unfold K; ring
      nlinarith
    have hd' : D+K ≤ n.sqrt := h1.trans hd
    have aux (a : ℕ) (ha : a ≤ R) : ((2*a+1+(a+1)*J:ℕ):ℝ) ≤ temperature n := by
      apply le_trans _ ht
      apply Nat.cast_le.mpr
      exact Nat.add_le_add (by change a ≤ reach J (m+1) at ha; omega)
        (Nat.mul_le_mul_right J (Nat.succ_le_succ ha))
    obtain ⟨E,hE,hp,hm⟩ := ih (by change D ≤ _; omega) (aux D (by omega))
    let L := √((K:ℝ)*temperature n^2/(4*(J:ℝ)^2))
    have ht' := temperature_pos n
    have hl : 0 < L := by unfold L; positivity
    have he : 4*(J:ℝ)^2*L^2 = K * temperature n^2 := by
      unfold L
      rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
    let w := windowW D (D+K) R
    let F : Test n := passes w L
    refine ⟨fun u b => E u b ∧ F u b,?_,?_,?_⟩
    · intro u b c H
      exact and_congr (hE u b c (fun i hi => H i (lt_of_lt_of_le hi (show D ≤ R by omega))))
        (reads_passes u b c H)
    · have hweak := weak_count hc h hj hk h1 hd' (aux _ h1) he
      have htc := test_contraction (k:=D+K) (R:=R) hl hE
      have htotal := totalCount_pos n
      have hcost : 0 ≤ (m:ℝ)*(3*C*exp 2)*totalCount n := by positivity
      rw [pow_succ,Nat.cast_succ]
      change (J:ℝ) * testCount (fun u b => E u b ∧ passes (windowW D (D+K) R) L u b) ≤ _
      unfold totalCount at *
      linear_combination (J:ℝ) * htc + 23/24 * hp + (2:ℝ)^n.sqrt * hweak + hcost / 24
    · have hmiss := lost_count hc h hj (show K=(D+1)*J^3 from rfl) (by omega : 0 < R) h2 hl he
      apply (mul_le_mul_of_nonneg_left (discard E F) (Nat.cast_nonneg J)).trans
      rw [mul_add,Nat.cast_succ]
      apply (add_le_add hm hmiss).trans_eq
      ring

#print axioms window_tests
end KiwiLean.R007.Switch
