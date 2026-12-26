import KiwiLean.R007.LogCell

/-! # Mean square accuracy of the discrete physical Gaussian field

The right endpoint approximation loses at most one unit of energy.
The missing tail and the perturbation in letter variances each cost
at most k²/d when the d low letters fit below the temperature.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian Finset
open scoped ENNReal Classical Topology RealInnerProductSpace

theorem cut_energy_lower {k d : ℕ} (h : k ≤ d) :
    2*(k:ℝ)-1-k^2/((d:ℝ)+1) ≤ ∑ i : Fin d, cutW k i.val ^ 2 := by
  induction d, h using Nat.le_induction with
  | base =>
    have he (i : Fin k) : cutW k i.val = 1 :=
      min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast i.isLt))
    simp only [he,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    field_simp
    linarith
  | succ d hd ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have he : cutW k d = (k:ℝ)/(d+1) :=
      min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast (show k ≤ d+1 by omega)))
    rw [he]
    apply le_trans _ (add_le_add_left ih _)
    have ht : (k:ℝ)^2/(d+1) - (k:ℝ)^2/(d+1+1) ≤ ((k:ℝ)/(d+1))^2 := by
      field_simp
      nlinarith [sq_nonneg (k:ℝ)]
    linarith

theorem log_cell_sum_energy {d : ℕ} (a : Fin d → ℝ) :
    ‖∑ i, a i • logCell i.val‖^2 = ∑ i, (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  simp [real_inner_smul_left,real_inner_smul_right,logCell_inner,
    show ∀ j : Fin d, i.val = j.val ↔ i = j from fun _ => Fin.val_inj,mul_ite,sq]

theorem capLoad_energy (k : ℕ) : ‖capLoad k‖^2 = 2*(k:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,capLoad,real_inner_smul_left,real_inner_smul_right,load_inner]
  simp only [sub_self,Gaussian.covariance,abs_zero,zero_div,add_zero,neg_zero,exp_zero,mul_one]
  rw [← sq,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]

def cellApprox (M : ℝ) (d k : ℕ) : Driving :=
  ∑ i : Fin d, (cutW k i.val * cellSD (cellSize M i.val)) • logCell i.val

theorem cell_error_energy {M : ℝ} (hM : 0 < M) {k d : ℕ} (hk : 0 < k) (h : k ≤ d)
    (hd : (d:ℝ) ≤ M) :
    ‖capLoad k - cellApprox M d k‖^2 ≤ 1 + 2*(k:ℝ)^2/d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hk.trans_le h
  let a (i : Fin d) := cutW k i.val * cellSD (cellSize M i.val)
  have he (i : Fin d) : (a i)^2 - 2*⟪capLoad k,a i • logCell i.val⟫ ≤
      ((k:ℝ)/M)^2 - cutW k i.val ^ 2 := by
    let x := cellSize M i.val
    let w := cutW k i.val
    have hx : 0 < x := by unfold x cellSize; positivity
    have hw : 0 ≤ w := by unfold w cutW; positivity
    have h1 : x ≤ 1 := (div_le_one hM).mpr
      (le_trans (by exact_mod_cast i.isLt : (i:ℝ)+1 ≤ d) hd)
    have h2 : w*x ≤ k/M := by
      unfold x cellSize
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (min_le_right 1 ((k:ℝ)/(i.val+1))) (by positivity : 0 ≤ (i.val:ℝ)+1)).trans_eq
          (div_mul_cancel₀ _ (by positivity))) hM.le
    have h3 := pow_le_pow_left₀ (mul_nonneg hw (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left (cell_sd_cost hx h1) hw).trans h2) 2
    rw [mul_pow,sq_abs] at h3
    have ha : 0 ≤ a i := mul_nonneg hw (cell_sd_positive hx).le
    rw [real_inner_smul_right]
    change (w*cellSD x)^2 - 2*(w*cellSD x*_) ≤ _ - w^2
    have hh := mul_le_mul_of_nonneg_left (capLoad_inner k hk i.val) ha
    change w*cellSD x*w ≤ w*cellSD x*_ at hh
    nlinarith only [hh,h3]
  have hs := sum_le_sum (s:=univ) (fun i _ => he i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← inner_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  have ht : (d:ℝ)*((k:ℝ)/M)^2 ≤ (k:ℝ)^2/d := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hp hd) 2) hp.le).trans_eq
    field_simp
  have hu := div_le_div_of_nonneg_left (sq_nonneg (k:ℝ)) hp
    (show (d:ℝ) ≤ d+1 by linarith)
  change ‖capLoad k - ∑ i, a i • logCell i.val‖^2 ≤ _
  rw [norm_sub_sq_real,capLoad_energy,log_cell_sum_energy]
  rw [mul_div_assoc]
  linarith only [hs,ht,hu,cut_energy_lower h]

#print axioms cell_error_energy
end KiwiLean.R007.Switch.Low
