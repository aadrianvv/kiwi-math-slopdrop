import KiwiLean.P6b.CliqueEquality
import KiwiLean.P6a.GraphRates

/-! Equality in the elementary lower bound on linear extensions gives
a single consecutive incomparability segment on an otherwise total chain. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

open Classical in
theorem extensions_ge_incomparabilities :
    (compGraph V)ᶜ.edgeFinset.card+1 ≤ extensions V := by
  classical
  let G := (compGraph V)ᶜ
  let h := G.edgeFinset.card
  have H := volume_product (compGraph V)
  rw [volume_extensions, mul_div_cancel₀ _ (show ((Fintype.card V).factorial:ℝ) ≠ 0 by positivity)] at H
  have hU : gridVolume G ≤ 1/((h:ℝ)+1) := (clique_le_pair G).trans (pairVolume_bound G)
  have he : 1 ≤ (extensions V:ℝ)*(1/((h:ℝ)+1)) :=
    H.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  have hr : (h:ℝ)+1 ≤ extensions V := by
    rw [mul_one_div,le_div_iff₀ (by positivity),one_mul] at he
    exact he
  change h+1 ≤ extensions V
  exact_mod_cast hr

open Classical in
theorem extensions_incomparability_equality
    (hn : ∃ a b, (compGraph V)ᶜ.Adj a b)
    (he : extensions V = (compGraph V)ᶜ.edgeFinset.card+1) :
    ∃ c : V,
      (∀ a b, a ≠ c → b ≠ c → a ≤ b ∨ b ≤ a) ∧
      (∀ a b d : V, a ≤ b → b ≤ d → a ≠ c → d ≠ c →
        ¬ a<c → ¬ c<a → ¬ d<c → ¬ c<d → ¬ b<c ∧ ¬ c<b) := by
  classical
  let G := (compGraph V)ᶜ
  let h := G.edgeFinset.card
  have H := volume_product (compGraph V)
  rw [volume_extensions, mul_div_cancel₀ _ (show ((Fintype.card V).factorial:ℝ) ≠ 0 by positivity),he,Nat.cast_add,Nat.cast_one] at H
  have hh : gridVolume G = 1/((h:ℝ)+1) := by
    refine le_antisymm ((clique_le_pair G).trans (pairVolume_bound G)) ?_
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using H)
  obtain ⟨c,hc⟩ := clique_volume_equality_star G hn hh
  refine ⟨c,fun a b ha hb ↦ ?_,fun _ _ _ hab hbd _ _ hac _ _ hcd ↦ ?_⟩
  · by_cases hab : a=b
    · exact Or.inl (le_of_eq hab)
    · by_contra! h
      have hh : G.Adj a b := ⟨hab,fun H ↦ H.elim (h.1 ∘ LT.lt.le) (h.2 ∘ LT.lt.le)⟩
      exact (hc a b hh).elim ha hb
  · exact ⟨fun hbc ↦ hac (hab.trans_lt hbc),fun hcb ↦ hcd (hcb.trans_le hbd)⟩

#print axioms extensions_ge_incomparabilities
#print axioms extensions_incomparability_equality
end
end KiwiLean.P6b
