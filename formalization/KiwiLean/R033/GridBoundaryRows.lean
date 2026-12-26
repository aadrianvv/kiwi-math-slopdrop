import KiwiLean.R033.GridOrdering

/-! The sum of reflected boundary rows is positive. The left row is
decreasing, since each adjacent column difference telescopes to two
positive values of the sign correlation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix Real

variable {n : ℕ}

theorem grid_alpha_zero (h : ℝ) : sechAlpha h 0 = 1 := by
  simp only [sechAlpha,Nat.cast_zero,zero_mul,zero_div,cosh_zero,inv_one,arcsin_one]
  field_simp

theorem grid_alpha_nonneg (h : ℝ) (i : ℕ) : 0 ≤ sechAlpha h i := by
  unfold sechAlpha
  exact mul_nonneg (by positivity) (arcsin_nonneg.mpr (inv_nonneg.mpr (cosh_pos _).le))

theorem grid_alpha_le (h : ℝ) (i : ℕ) : sechAlpha h i ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two _) (by positivity : 0 ≤ 2/π)) ?_
  apply le_of_eq
  field_simp

theorem gridA_abs (h : ℝ) (i j : Fin n) : |sechGridA n h i j| ≤ 1 := by
  simp only [sechGridA,of_apply,abs_mul,abs_of_nonneg (grid_alpha_nonneg _ _)]
  refine (mul_le_of_le_one_left (grid_alpha_nonneg _ _) ?_).trans (grid_alpha_le _ _)
  unfold sechGridS
  simp only [of_apply]
  split_ifs <;> norm_num

theorem gridS_rev (i j : Fin n) : sechGridS n i.rev j.rev = -sechGridS n i j := by
  simp only [sechGridS,of_apply,Fin.rev_lt_rev]
  split_ifs <;> first | norm_num1; done | omega

theorem gridA_rev (h : ℝ) (i j : Fin n) :
    sechGridA n h i.rev j.rev = -sechGridA n h i j := by
  have e : Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := by
    simp only [Nat.dist,Fin.val_rev]
    omega
  change sechGridS n i.rev j.rev * sechAlpha h (Nat.dist i.rev.val j.rev.val) =
    -(sechGridS n i j * sechAlpha h (Nat.dist i.val j.val))
  rw [gridS_rev,e,neg_mul]

theorem gridMatrix_rev (h : ℝ) (i j : Fin n) :
    signGridMatrix n h i.rev j.rev = signGridMatrix n h i j := by
  simp only [signGridMatrix,Matrix.sub_apply,one_apply,Fin.rev_injective.eq_iff,mul_apply]
  rw [←Equiv.sum_comp Fin.revPerm (fun k => sechGridS n i.rev k * sechGridA n h k j.rev)]
  simp only [show (Fin.revPerm : Fin n → Fin n) = Fin.rev from rfl,gridS_rev,gridA_rev,neg_mul_neg]

theorem gridA_first (h : ℝ) (j : Fin (n+1)) :
    (if 0 = j then (1:ℝ) else 0) + sechGridA (n+1) h 0 j = sechAlpha h j.val := by
  rcases (Fin.zero_le j).eq_or_lt with e|l
  · subst j
    simp [sechGridA,sechGridS,grid_alpha_zero]
  · simp [sechGridA,sechGridS,l,l.ne]

theorem gridMatrix_first (h : ℝ) (j : Fin (n+1)) :
    signGridMatrix (n+1) h 0 j = sechAlpha h j.val - ∑ k, sechGridA (n+1) h k j := by
  rw [signGridMatrix,Matrix.sub_apply,one_apply,mul_apply,←gridA_first,
    Fin.sum_univ_succ,Fin.sum_univ_succ]
  have e (k : Fin n) : sechGridS (n+1) 0 k.succ = 1 := by simp [sechGridS]
  simp only [e,one_mul,show sechGridS (n+1) 0 0 = 0 by simp [sechGridS],zero_mul]
  ring

theorem gridMatrix_both (h : ℝ) (j : Fin (n+1)) :
    signGridMatrix (n+1) h 0 j + signGridMatrix (n+1) h 0 j.rev =
      sechAlpha h j.val + sechAlpha h j.rev.val := by
  rw [gridMatrix_first,gridMatrix_first,
    ←Equiv.sum_comp Fin.revPerm (fun k => sechGridA (n+1) h k j.rev)]
  simp only [show (Fin.revPerm : Fin (n+1) → Fin (n+1)) = Fin.rev from rfl,gridA_rev,
    Finset.sum_neg_distrib]
  ring

theorem gridA_succ (h : ℝ) (i j : Fin n) :
    sechGridA (n+1) h i.succ j.succ = sechGridA (n+1) h i.castSucc j.castSucc := by
  simp [sechGridA,sechGridS]

theorem gridMatrix_first_mono (n : ℕ) (h : ℝ) : Antitone (signGridMatrix (n+1) h 0) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  have a : sechGridA (n+1) h 0 i.succ = sechAlpha h i.succ.val := by
    simpa [(Fin.succ_ne_zero i).symm] using gridA_first h i.succ
  have z : sechGridA (n+1) h (Fin.last n) i.castSucc ≤ 0 := by
    have l := Fin.castSucc_lt_last i
    simp only [sechGridA,sechGridS,of_apply,ite_eq_right l.not_gt,ite_eq_left l,neg_one_mul]
    exact neg_nonpos.mpr (grid_alpha_nonneg _ _)
  rw [gridMatrix_first,gridMatrix_first,Fin.sum_univ_succ (fun k => sechGridA (n+1) h k i.succ),
    Fin.sum_univ_castSucc (fun k => sechGridA (n+1) h k i.castSucc),a]
  simp_rw [gridA_succ]
  linarith [grid_alpha_nonneg h i.castSucc.val]

theorem gridMatrix_first_start (n : ℕ) (h : ℝ) : 1 ≤ signGridMatrix (n+1) h 0 0 := by
  rw [gridMatrix_first,Fin.val_zero,grid_alpha_zero]
  refine le_sub_iff_add_le.mpr (add_le_of_nonpos_right (Finset.sum_nonpos fun k _ => ?_))
  rcases (Fin.zero_le k).eq_or_lt with e|l
  · subst k
    simp [sechGridA,sechGridS]
  · simp only [sechGridA,sechGridS,of_apply,ite_eq_right l.not_gt,ite_eq_left l,neg_one_mul]
    exact neg_nonpos.mpr (grid_alpha_nonneg _ _)

theorem gridMatrix_first_end (n : ℕ) (h : ℝ) :
    signGridMatrix (n+2) h 0 (Fin.last (n+1)) ≤ 0 := by
  have ne : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp [Fin.ext_iff]
  rw [signGridMatrix,Matrix.sub_apply,one_apply,ite_eq_right ne,mul_apply]
  refine sub_nonpos.mpr (Finset.sum_nonneg fun k _ => ?_)
  have sk : 0 ≤ sechGridS (n+2) 0 k := by simp [sechGridS]; split <;> norm_num
  have sl : 0 ≤ sechGridS (n+2) k (Fin.last (n+1)) := by
    simp [sechGridS,(Fin.le_last k).not_gt]
    split <;> norm_num
  exact mul_nonneg sk (mul_nonneg sl (grid_alpha_nonneg _ _))

theorem gridMatrix_first_abs (n : ℕ) (h : ℝ) (i : Fin (n+1)) :
    |signGridMatrix (n+1) h 0 i| ≤ (n:ℝ)+1 := by
  rw [signGridMatrix,Matrix.sub_apply,one_apply,mul_apply,Fin.sum_univ_succ]
  have e (k : Fin n) : sechGridS (n+1) 0 k.succ = 1 := by simp [sechGridS]
  simp only [e,one_mul,show sechGridS (n+1) 0 0 = 0 by simp [sechGridS],zero_mul,zero_add]
  apply le_trans (abs_sub _ _)
  rw [add_comm]
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact le_trans (Finset.sum_le_sum fun k _ => gridA_abs h k.succ i) (by simp)
  · split <;> norm_num

#print axioms gridMatrix_first_mono
end KiwiLean.R033
