module

public import KiwiLean.P16a.RandomCount

/-! Total charges of an overloaded set of vertices. For a uniform sample
without replacement each witness is a fixed collection of sampled edges. -/
@[expose] public section
namespace KiwiLean.P16a.Critical.Alteration
open Finset

variable {α : Type} [DecidableEq α] {X Y : Finset α} {m k : ℕ}

private lemma contains_bound (hY : Y ⊆ X) (hk : Y.card = k) :
    #{T ∈ X.powersetCard m | Y ⊆ T} ≤ (X.card-k).choose (m-k) := by
  rw [← hk, ← card_sdiff_of_subset hY, ← card_powersetCard]
  refine card_le_card_of_injOn (fun T => T \ Y) ?_ ?_
  · intro T hT
    obtain ⟨hT, hYT⟩ := mem_filter.mp hT
    obtain ⟨htx, hmt⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff htx Subset.rfl,
      by rw [card_sdiff_of_subset hYT, hmt]⟩
  · intro T hT U hU he
    have ht := (mem_filter.mp hT).2
    have hu := (mem_filter.mp hU).2
    exact (sdiff_union_of_subset ht).symm.trans
      ((congrArg (· ∪ Y) he).trans (sdiff_union_of_subset hu))

private lemma charge_count (hy : Y ⊆ X) (m k : ℕ) :
    ∑ T ∈ X.powersetCard m, (T ∩ Y).card.choose k ≤
      Y.card.choose k * (X.card-k).choose (m-k) := by
  have he (T : Finset α) :
      (T ∩ Y).card.choose k = ∑ W ∈ Y.powersetCard k, if W ⊆ T then 1 else 0 := by
    have hh : (T ∩ Y).powersetCard k = (Y.powersetCard k).filter (fun W => W ⊆ T) := by
      ext W
      simp only [mem_powersetCard,mem_filter,subset_inter_iff]
      tauto
    rw [← card_powersetCard, hh,card_filter]
  simp_rw [he]
  rw [sum_comm, ← card_powersetCard, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun W hW => ?_
  obtain ⟨hw,hk⟩ := mem_powersetCard.mp hW
  rw [← card_filter]
  exact contains_bound (hw.trans hy) hk

/-- Count all overloaded witnesses with their full multiplicity. -/
theorem charge_bound (hY : Y ⊆ X) (hx : 0 < X.card) (m k : ℕ) {p : ℝ}
    (hp : (Y.card:ℝ) ≤ X.card*p) :
    (↑(∑ T ∈ X.powersetCard m, (T ∩ Y).card.choose k) : ℝ) ≤
      (X.card.choose m : ℝ) * m.choose k * p^k := by
  by_cases hk : k ≤ m
  · have hxy := Random.choose_ratio (card_le_card hY) hx k
    have hp' : (Y.card : ℝ) / X.card ≤ p := (div_le_iff₀' (by positivity)).mpr hp
    have hr := hxy.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp' k) (by positivity))
    calc
      _ ≤ (Y.card.choose k : ℝ) * (X.card-k).choose (m-k) := by
        exact_mod_cast charge_count hY m k
      _ ≤ _ := by
        have hcast : (X.card.choose m : ℝ) * m.choose k =
            X.card.choose k * (↑((X.card-k).choose (m-k)) : ℝ) := by
          exact_mod_cast Nat.choose_mul (n := X.card) hk
        rw [hcast, mul_right_comm]
        exact mul_le_mul_of_nonneg_right hr (by positivity)
  · have he (T : Finset α) (hT : T ∈ X.powersetCard m) : (T ∩ Y).card.choose k = 0 :=
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt
        ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hT).2) (lt_of_not_ge hk))
    rw [sum_eq_zero he,Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

end KiwiLean.P16a.Critical.Alteration
