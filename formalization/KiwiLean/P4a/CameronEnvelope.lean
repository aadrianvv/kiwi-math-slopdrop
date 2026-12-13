import KiwiLean.P4a.LampertiBand

/-! A single finite-energy direction dominates the whole decaying
barrier on the positive half-line. Each lag uses its nearest preceding
integer, and all other contributions are nonnegative. -/
namespace KiwiLean.P4a
open Set Real
open scoped RealInnerProductSpace
noncomputable section

variable {H C ε : ℝ}

theorem corr_nonneg (h₀ : 0 < H) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ corr H t := by
  have he : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hr : (1-exp (-t))^(2*H) ≤ 1 :=
    Real.rpow_le_one he (sub_le_self _ (exp_pos _).le) (by positivity)
  exact div_nonneg (add_nonneg (exp_pos _).le
    (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hr))) (by norm_num)

theorem cameron_envelope (h₀ : 0 < H) (h₁ : H < 1) (hC : 0 < C) (hε : 0 < ε) :
    ∃ b : Paired, ‖b‖ = 1 ∧ ∃ a : ℝ, ∀ t : ℝ, 0 ≤ t →
      C*exp (-ε*t) ≤ a*⟪lampertiLoad h₀ h₁ t,b⟫ := by
  let L := lampertiLoad h₀ h₁
  let d := C * (2*exp H)
  have hd : 0 < d := by unfold d; positivity
  let v := fun n : ℕ ↦ (d * exp (-ε*(n:ℝ))) • L (n:ℝ)
  have hu (t : ℝ) : ‖L t‖ = 1 := by
    have hh : ⟪L t,L t⟫ = 1 := by
      unfold L
      rw [corr_gram,sub_self,abs_zero,corr_zero h₀]
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (L t)]
  have hs : Summable v := by
    apply Summable.of_norm
    have h := (summable_geometric_of_lt_one (exp_pos (-ε)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))).mul_left d
    refine h.congr fun n ↦ ?_
    dsimp only [v]
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity),
      mul_comm (-ε),exp_nat_mul]
  let w := ∑' n, v n
  have hw (t : ℝ) (ht : 0 ≤ t) : C*exp (-ε*t) ≤ ⟪L t,w⟫ := by
    let n := ⌊t⌋₊
    have hn : (n:ℝ) ≤ t := Nat.floor_le ht
    have hn' : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
    have hi (j : ℕ) : innerSL ℝ (L t) (v j) = d*exp (-ε*j)*corr H |t-j| := by
      simp only [innerSL_apply_apply,v,L,real_inner_smul_right,corr_gram]
    have hv (j : ℕ) : 0 ≤ innerSL ℝ (L t) (v j) := by
      rw [hi]
      exact mul_nonneg (by positivity) (corr_nonneg h₀ (abs_nonneg _))
    have hj : innerSL ℝ (L t) (v n) ≤ ⟪L t,w⟫ := by
      simpa only [Finset.sum_singleton,innerSL_apply_apply,w] using sum_le_hasSum ({n} : Finset ℕ)
        (fun j _ ↦ hv j) (hs.hasSum.mapL (innerSL ℝ (L t)))
    have hr : exp (-H)/2 ≤ corr H |t-n| := by
      rw [abs_of_nonneg (sub_nonneg.mpr hn)]
      exact corr_floor h₀ ⟨sub_nonneg.mpr hn,by linarith⟩
    rw [hi] at hj
    calc
      _ ≤ C*exp (-ε*n) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hC.le
      _ = d*exp (-ε*n)*(exp (-H)/2) := by
        unfold d
        rw [exp_neg]
        field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left hr (by positivity)).trans hj
  have hn : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h := hw 0 le_rfl
    rw [hz,inner_zero_right,mul_zero,exp_zero,mul_one] at h
    exact hC.not_ge h
  refine ⟨‖w‖⁻¹ • w,?_,‖w‖,fun t ht ↦ ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  · rw [real_inner_smul_right,mul_inv_cancel_left₀ hn.ne']
    exact hw t ht

#print axioms cameron_envelope
end
end KiwiLean.P4a
