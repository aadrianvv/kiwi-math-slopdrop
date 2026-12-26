import KiwiLean.R007.TentLoss

/-! # Multiplying the loss over disjoint scales at exact area -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

private theorem separate {d D : ℕ} (f g : Bits d → ℝ)
    (hf : ∀ b c, (∀ i : Fin d, i.val < D → b i = c i) → f b = f c)
    (hg : ∀ b c, (∀ i : Fin d, D ≤ i.val → b i = c i) → g b = g c) :
    (2:ℝ)^d * (∑ b, f b * g b) = (∑ b, f b) * ∑ b, g b := by
  let h (z : Bits d × Bits d) : Bits d × Bits d :=
    (fun i => if i.val < D then z.1 i else z.2 i,fun i => if i.val < D then z.2 i else z.1 i)
  have hi : Function.Involutive h := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases he : i.val < D <;> simp [h,he]
  let e : (Bits d × Bits d) ≃ (Bits d × Bits d) := ⟨h,h,hi,hi⟩
  have H := e.sum_comp (fun z => f z.1 * g z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at H
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    show (Fintype.card (Bits d):ℝ) = 2^d by simp [Bits]] at H
  rw [← H,sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  rw [hf _ b (by intro i h; exact ite_eq_left h),hg _ c (by intro i h; exact ite_eq_right (not_lt.mpr h))]

def account (M : ℝ) (J : ℕ) (a : ℝ) (m : ℕ) (u : DurfeeCode) :=
  ∏ j ∈ range m, credit M J a j u

theorem account_nonneg {J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (M : ℝ) (m : ℕ) (u : DurfeeCode) : 0 ≤ account M J a m u :=
  prod_nonneg fun _ _ => credit_nonneg hj ha ha' _ _ _

theorem peak_product {n J : ℕ} (hj : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (u : atArea n) (y : ℕ → ℝ) (m : ℕ) (hd : 4^m ≤ u.val.d) :
    (∑ b, exp (-a * ∑ j ∈ range m, |linear u b (tentW j) - y j|)) ≤
      2^n.sqrt * account (temperature n) J a m u.val := by
  induction m with
  | zero => simp [account]
  | succ m ih =>
    let f (b : Bits n.sqrt) := exp (-a * ∑ j ∈ range m, |linear u b (tentW j) - y j|)
    let g (b : Bits n.sqrt) := exp (-a * |linear u b (tentW m) - y m|)
    have hf (b c : Bits n.sqrt) (h : ∀ i : Fin n.sqrt, i.val < 4^m → b i = c i) : f b = f c := by
      unfold f
      congr 2
      apply sum_congr rfl
      intro j hj
      congr 2
      rw [linear_as_sum,linear_as_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.val < 4^m
      · rw [h i hi]
      have h' := (Nat.pow_le_pow_right (show 0 < 4 by decide) (show j+1 ≤ m from mem_range.mp hj)).trans
        (le_of_not_gt hi)
      rw [tent_right h',zero_mul,zero_mul]
    have hg (b c : Bits n.sqrt) (h : ∀ i : Fin n.sqrt, 4^m ≤ i.val → b i = c i) : g b = g c := by
      unfold g
      congr 4
      rw [linear_as_sum,linear_as_sum]
      apply sum_congr rfl
      intro i _
      by_cases hi : 4^m ≤ i.val
      · rw [h i hi]
      rw [tent_left (lt_of_not_ge hi),zero_mul,zero_mul]
    simp only [sum_range_succ,mul_add,exp_add]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n.sqrt by positivity)
    rw [separate f g hf hg,account,prod_range_succ]
    have ht := ih (le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)) hd)
    apply (mul_le_mul ht (one_peak hj ha ha' u m hd (y m))
      (sum_nonneg fun _ _ => (exp_pos _).le)
      (mul_nonneg (by positivity) (account_nonneg hj ha ha' ..))).trans_eq
    unfold account
    ring

private theorem account_ignores {m i : ℕ} (hi : 4^m ≤ i) (M a : ℝ) (J : ℕ) :
    Ignores i (account M J a m) := by
  intro u v hd h
  unfold account
  apply prod_congr rfl
  intro j hj
  unfold credit
  congr 2
  apply sum_congr rfl
  intro t _
  have ht := (center_bounds j t).2.trans_le
    ((Nat.pow_le_pow_right (show 0 < 4 by decide) (show j+1 ≤ m from mem_range.mp hj)).trans hi)
  rw [narrow,narrow,hd,signal_val,signal_val,h _ ht.ne]

theorem paid_account {M P : ℝ} (h : Paid M P (fun _ => 1))
    {J : ℕ} (hj : 0 < J) (hj' : 4 * exp 2 ≤ J) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (m : ℕ) (hd : (J:ℝ)*4^m ≤ M) :
    Paid M (P * (1-loss J a/2)^m) (account M J a m) := by
  obtain ⟨hp,hq⟩ := loss_range hj ha ha'
  have hu : 0 ≤ 1-loss J a/2 := by linarith
  have hv := h.pp
  induction m with
  | zero => simpa [show account M J a 0 = fun _ => 1 by funext u; simp [account]] using h
  | succ m ih =>
    let F := account M J a m
    let B := P * (1-loss J a/2)^m
    have H : Paid M B F := ih ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (Nat.le_succ m)) (Nat.cast_nonneg J)).trans hd)
    refine ⟨h.mp,by positivity,account_nonneg hj ha ha' _ _,?_,?_⟩
    · intro u; simp [account,credit,narrow,flip,signal,weightX,countX,abs_div,abs_sub_comm]
    intro n
    let S (u : DurfeeCode) := ∑ t : Fin (4^m), yes (narrow M J (center m t) u)
    have hw (t : Fin (4^m)) := weighted_spread H (account_ignores (center_bounds m t).1 M a J)
      n hj (by
        apply le_trans _ hd
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (center_bounds m t).2) (Nat.cast_nonneg _))
    have ht := sum_le_sum (s:=univ) (fun t _ => hw t)
    rw [← mul_sum,sum_comm,mul_sum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    have hs : (∑ u : atArea n, F u.val * S u.val) ≤ 4^m * (B * exp (n/M)) / 4 := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < J by positivity)
      unfold S
      simp only [mul_sum] at *
      push_cast at ht
      apply ht.trans
      have hh := H.pp
      linear_combination (4:ℝ)^m * B * exp (n/M) / 4 * hj'
    unfold charge
    simp only [account,prod_range_succ,credit]
    change (∑ u : atArea n, F u.val * (1-loss J a + 2*loss J a/4^m * S u.val)) ≤ _
    simp only [mul_add,mul_left_comm (F _) (2*loss J a/4^m),sum_add_distrib,← sum_mul,← mul_sum]
    rw [pow_succ]
    apply (add_le_add (mul_le_mul_of_nonneg_right (H.price n) (show 0 ≤ 1-loss J a by linarith))
      (mul_le_mul_of_nonneg_left hs (by positivity))).trans_eq
    unfold B
    field_simp
    ring

#print axioms peak_product
#print axioms paid_account
end KiwiLean.R007.Switch.Pressure
