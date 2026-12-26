import KiwiLean.R033.GridSchur

/-! The two eigenvalues of the boundary response are at least one.
For their difference we pair reflected sites and use both monotonicities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Matrix
variable {n : ℕ} {h : ℝ} {v : Fin (n+2) → ℝ}

theorem gridResponse_left (h : ℝ) (v : Fin (n+2) → ℝ) :
    gridResponse h v 0 = ∑ i, signGridMatrix (n+2) h 0 i * v i := rfl

theorem gridResponse_right (h : ℝ) (v : Fin (n+2) → ℝ) :
    gridResponse h v 1 = ∑ i, signGridMatrix (n+2) h 0 i.rev * v i := by
  change (∑ i, signGridMatrix (n+2) h (Fin.last (n+1)) i * v i) = _
  have e (i : Fin (n+2)) :
      signGridMatrix (n+2) h (Fin.last (n+1)) i = signGridMatrix (n+2) h 0 i.rev := by
    simpa using gridMatrix_rev h 0 i.rev
  simp_rw [e]

theorem gridResponse_sum_lower (h : ℝ) (first : v 0 = 1) (p : ∀ i, 0 ≤ v i) :
    1 ≤ gridResponse h v 0 + gridResponse h v 1 := by
  rw [gridResponse_left,gridResponse_right,←Finset.sum_add_distrib]
  simp_rw [←add_mul,gridMatrix_both]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin (n+2) =>
    (sechAlpha h i.val + sechAlpha h i.rev.val) * v i)
    (fun i _ => mul_nonneg (add_nonneg (grid_alpha_nonneg _ _) (grid_alpha_nonneg _ _)) (p i))
      (Finset.mem_univ 0))
  rw [first,mul_one,Fin.val_zero,grid_alpha_zero]
  exact le_add_of_nonneg_right (grid_alpha_nonneg _ _)

theorem gridResponse_diff_lower (h : ℝ) (first : v 0 = 1) (last : v (Fin.last (n+1)) = 0)
    (anti : ∀ i, i ≤ i.rev → v i.rev ≤ v i) :
    1 ≤ gridResponse h v 0 - gridResponse h v 1 := by
  let f := signGridMatrix (n+2) h 0
  let d := fun i : Fin (n+2) => f i - f i.rev
  have pos : 1 ≤ f 0 - f (Fin.last (n+1)) :=
    le_sub_iff_add_le.mpr ((add_le_of_nonpos_right (gridMatrix_first_end n h)).trans
      (gridMatrix_first_start (n+1) h))
  have refl (i : Fin (n+2)) : d i.rev = -d i := by simp [d,neg_sub]
  have nn (i : Fin (n+2)) (il : i ≤ i.rev) : 0 ≤ d i * (v i-v i.rev) := by
    exact mul_nonneg (sub_nonneg.mpr (gridMatrix_first_mono _ h il)) (sub_nonneg.mpr (anti i il))
  have point (i : Fin (n+2)) :
      (if i = 0 then (1:ℝ) else 0) + (if i = Fin.last (n+1) then 1 else 0) ≤
        d i * (v i - v i.rev) := by
    by_cases z : i = 0
    · subst i
      simpa [d,first,last,Fin.ext_iff] using pos
    by_cases e : i = Fin.last (n+1)
    · subst i
      simp only [ite_eq_right z,ite_true,zero_add,last,Fin.rev_last,first,d]
      linarith
    rw [ite_eq_right z,ite_eq_right e,zero_add]
    rcases le_total i i.rev with il|il
    · exact nn i il
    simpa only [refl,Fin.rev_rev,neg_mul,←mul_neg,neg_sub] using nn i.rev (by simpa)
  have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  have ev : (∑ i, d i * v i.rev) = -(∑ i, d i * v i) := by
    rw [←Equiv.sum_comp Fin.revPerm (fun i => d i * v i.rev)]
    simp only [show (Fin.revPerm : Fin (n+2) → Fin (n+2)) = Fin.rev from rfl,
      refl,Fin.rev_rev,neg_mul,Finset.sum_neg_distrib]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_sub,
    Finset.sum_sub_distrib,ev] at s
  rw [gridResponse_left,gridResponse_right,←Finset.sum_sub_distrib]
  simp_rw [←sub_mul]
  change 1 ≤ ∑ i, d i * v i
  linarith

theorem gridResponse_bound (hp : 0 < h) (a : gridHarmonic h v) (first : v 0 = 1)
    (last : v (Fin.last (n+1)) = 0) :
    1 ≤ (gridResponse h v 0 + gridResponse h v 1) * (gridResponse h v 0 - gridResponse h v 1) ∧
    (gridResponse h v 0 + gridResponse h v 1) * (gridResponse h v 0 - gridResponse h v 1) ≤
      4*((n : ℝ)+2)^4 := by
  obtain ⟨p,q,m⟩ := a.bounds hp first last
  have lo := gridResponse_sum_lower h first p
  have hi := gridResponse_diff_lower h first last m
  have abs (u : Fin (n+2) → Fin (n+2)) :
      |∑ i, signGridMatrix (n+2) h 0 (u i) * v i| ≤ ((n : ℝ)+2)^2 := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    have pt (i : Fin (n+2)) : |signGridMatrix (n+2) h 0 (u i) * v i| ≤ (n:ℝ)+2 := by
      rw [abs_mul,abs_of_nonneg (p _)]
      refine (mul_le_of_le_one_right (abs_nonneg _) (q _)).trans ?_
      simpa [Nat.cast_add,add_assoc,one_add_one_eq_two] using gridMatrix_first_abs (n+1) h (u i)
    refine (Finset.sum_le_sum fun i _ => pt i).trans ?_
    simp [sq,mul_add]
  have b0 : |gridResponse h v 0| ≤ ((n : ℝ)+2)^2 := by rw [gridResponse_left]; exact abs id
  have b1 : |gridResponse h v 1| ≤ ((n : ℝ)+2)^2 := by rw [gridResponse_right]; exact abs Fin.rev
  constructor
  · exact one_le_mul_of_one_le_of_one_le lo hi
  · have l : gridResponse h v 0 + gridResponse h v 1 ≤ 2*((n:ℝ)+2)^2 :=
      by linarith [(le_abs_self _).trans b0,(le_abs_self _).trans b1]
    have r : gridResponse h v 0 - gridResponse h v 1 ≤ 2*((n:ℝ)+2)^2 :=
      by linarith [(le_abs_self _).trans b0,(neg_le_abs _).trans b1]
    exact (mul_le_mul l r (zero_le_one.trans hi) (by positivity)).trans_eq (by ring)

#print axioms gridResponse_bound
end KiwiLean.R033
