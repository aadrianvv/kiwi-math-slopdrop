import KiwiLean.P6b.ExactWordMass
import KiwiLean.P6b.ExactNonstarLabels

/-! The projection to touched labels can be evaluated before summing over
all within-color permutations. Each fiber fixes its touched coordinates. -/
namespace KiwiLean.P6b.ExactWordAssignment

open Finset
noncomputable section

variable {I α U L : Type*} [Fintype I] [Finite U] {m : I → ℕ}

theorem assign_fibers_bound [Fintype L] (F : U → L)
    (σ : U ↪ (∀ i, Equiv.Perm (Fin (m i))))
    (S : ∀ i, Finset (Fin (m i)))
    (hs : ∀ {u u' : U}, F u = F u' → ∀ i, ∀ j ∈ S i, σ u i j = σ u' i j) :
    Nat.card U ≤ Fintype.card L * ∏ i, (m i - (S i).card).factorial := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F),Nat.card_sigma]
  let B := ∏ i, (m i - (S i).card).factorial
  have H (a : L) : Nat.card {u // F u = a} ≤ B := by
    by_cases h : Nonempty {u // F u = a}
    · let u₀ := Classical.choice h
      let g : {u // F u = a} → Across S (fun i j ↦ σ u₀.val i j) :=
        fun u ↦ ⟨σ u.val,fun i j hj ↦ hs (u.property.trans u₀.property.symm) i j hj⟩
      have hin : Function.Injective g := fun u u' he ↦
        Subtype.ext (σ.injective (congrArg Subtype.val he))
      let _ : Finite (Across S (fun i j ↦ σ u₀.val i j)) :=
        Finite.of_injective _ Subtype.val_injective
      exact (Nat.card_le_card_of_injective g hin).trans (across_card_le _ _)
    · have _ : IsEmpty {u // F u = a} := not_nonempty_iff.mp h
      simp
  calc
    _ ≤ ∑ _ : L, B := sum_le_sum (fun a _ ↦ H a)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; rfl

theorem normalized_fibers_bound [Fintype L] (F : U → L)
    (σ : U ↪ (∀ i, Equiv.Perm (Fin (m i))))
    (S : ∀ i, Finset (Fin (m i))) {b : ℝ} (hb : 0 < b)
    (hm : ∀ i, b ≤ (m i - (S i).card + 1 : ℕ))
    (hs : ∀ {u u' : U}, F u = F u' → ∀ i, ∀ j ∈ S i, σ u i j = σ u' i j) :
    (Nat.card U : ℝ)/(∏ i, (m i).factorial : ℕ) ≤
      (Fintype.card L:ℝ)*(b⁻¹)^(∑ i, (S i).card) := by
  have hD : 0 < (((∏ i, (m i).factorial):ℕ):ℝ) := by push_cast; positivity
  calc
    _ ≤ (((Fintype.card L * ∏ i, (m i - (S i).card).factorial):ℕ):ℝ)/
          (∏ i, (m i).factorial : ℕ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast assign_fibers_bound F σ S hs) hD.le
    _ = (Fintype.card L:ℝ) *
          ∏ i, (((m i - (S i).card).factorial:ℝ)/(m i).factorial) := by
      push_cast
      rw [prod_div_distrib,mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← prod_pow_eq_pow_sum]
      apply prod_le_prod₀ (fun i _ ↦ by positivity)
      intro i _
      have h := (S i).card_le_univ
      rw [Fintype.card_fin] at h
      exact block_mass_le h hb (hm i)

#print axioms normalized_fibers_bound

end
end KiwiLean.P6b.ExactWordAssignment
