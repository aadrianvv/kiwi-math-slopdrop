import KiwiLean.P6b.ExactWordAssignment

/-! A constraint on prescribed distinct positions in every block factors
exactly. In particular its probability has one inverse block-size factor
per touched position. -/
namespace KiwiLean.P6b.ExactWordAssignment

open Equiv Finset
noncomputable section

variable {I : Type*} [Fintype I] {m : I → ℕ}

def Across (S : ∀ i, Finset (Fin (m i))) (f : ∀ i, Fin (m i) → Fin (m i)) :=
  {σ : ∀ i, Equiv.Perm (Fin (m i)) // ∀ i, ∀ x ∈ S i, σ i x = f i x}

def acrossEquiv (S : ∀ i, Finset (Fin (m i))) (f : ∀ i, Fin (m i) → Fin (m i)) :
    Across S f ≃ ∀ i, Assign (S i) (f i) where
  toFun p i := ⟨p.val i,p.property i⟩
  invFun p := ⟨fun i ↦ (p i).val,fun i ↦ (p i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem across_card_le (S : ∀ i, Finset (Fin (m i))) (f : ∀ i, Fin (m i) → Fin (m i)) :
    Nat.card (Across S f) ≤ ∏ i, (m i - (S i).card).factorial := by
  classical
  rw [Nat.card_congr (acrossEquiv S f),Nat.card_pi]
  exact prod_le_prod fun i _ ↦ by simpa only [Fintype.card_fin] using card_assign_le (S i) (f i)

theorem across_card_of_injOn
    (S : ∀ i, Finset (Fin (m i))) (f : ∀ i, Fin (m i) → Fin (m i))
    (hf : ∀ i, Set.InjOn (f i) (S i)) :
    Nat.card (Across S f) = ∏ i, (m i - (S i).card).factorial := by
  classical
  rw [Nat.card_congr (acrossEquiv S f),Nat.card_pi]
  apply prod_congr rfl
  intro i _
  simpa only [Fintype.card_fin] using card_assign_of_injOn (S i) (f i) (hf i)

theorem block_mass_le {m q : ℕ} (hq : q ≤ m) {b : ℝ} (hb : 0 < b)
    (h : b ≤ (m-q+1 : ℕ)) :
    ((m-q).factorial:ℝ) / m.factorial ≤ (b⁻¹)^q := by
  have hh (j : ℕ) (hj : j ≤ q) :
      ((m-q).factorial:ℝ) * b^j ≤ ((m-q+j).factorial:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← mul_assoc,show m-q+(j+1) = m-q+j+1 by omega,Nat.factorial_succ]
      push_cast
      calc
        _ ≤ ((m-q+j).factorial:ℝ) * b :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hj)) hb.le
        _ ≤ _ := by
          rw [mul_comm]
          have ht : (m-q+1 : ℕ) ≤ m-q+j+1 := by omega
          have ht' : ((m-q+1 : ℕ):ℝ) ≤ ((m-q : ℕ):ℝ)+(j:ℝ)+1 := by
            exact_mod_cast ht
          exact mul_le_mul_of_nonneg_right (h.trans ht') (by positivity)
  have he := hh q (le_rfl)
  rw [Nat.sub_add_cancel hq] at he
  rw [inv_pow, ← one_div]
  exact (div_le_div_iff₀ (by positivity) (pow_pos hb _)).2 (by simpa using he)

theorem across_mass_le (S : ∀ i, Finset (Fin (m i))) (f : ∀ i, Fin (m i) → Fin (m i))
    {b : ℝ} (hb : 0 < b) (hs : ∀ i, b ≤ (m i-(S i).card+1 : ℕ)) :
    (Nat.card (Across S f):ℝ) / (∏ i, (m i).factorial : ℕ) ≤
      (b⁻¹) ^ (∑ i, (S i).card) := by
  classical
  have hc : ∀ i, (S i).card ≤ m i := fun i ↦ by
    simpa only [Fintype.card_fin] using (S i).card_le_univ
  push_cast
  calc
    _ ≤ (∏ i, ((m i-(S i).card).factorial:ℝ))/(∏ i, ((m i).factorial:ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast across_card_le S f
    _ = ∏ i, (((m i-(S i).card).factorial:ℝ)/(m i).factorial) := by
      rw [prod_div_distrib]
    _ ≤ ∏ i, (b⁻¹)^((S i).card) :=
      prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ block_mass_le (hc i) hb (hs i))
    _ = _ := by rw [prod_pow_eq_pow_sum]

#print axioms across_mass_le
#print axioms across_card_of_injOn

end
end KiwiLean.P6b.ExactWordAssignment
