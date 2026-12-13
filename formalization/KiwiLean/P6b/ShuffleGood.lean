import KiwiLean.P6b.ShuffleVariance
import KiwiLean.P6b.ShuffleMidpoint

/-! A single deviation event controls all four midpoint letter counts. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

open Classical in
theorem shuffle_four_counts {A C : Finset V} (hC : C ⊆ A)
    {j : ℕ} (hj : 2 ≤ j) (hn : j ≤ A.card)
    (D : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hμ :
      let μ := (C.card:ℝ)*(j:ℝ)/A.card
      (D:ℝ)+δ < μ ∧ (D:ℝ)+δ < j-μ ∧
        (D:ℝ)+δ < C.card-μ ∧ (D:ℝ)+δ < A.card-C.card-j+μ) :
    (((A.powersetCard j).filter (fun S ↦
      (C ∩ S).card ≤ D ∨ (S \ C).card ≤ D ∨ (C \ S).card ≤ D ∨
        (A \ (C ∪ S)).card ≤ D)).card:ℝ) / (A.card.choose j:ℝ)
        ≤ (C.card:ℝ)/(4*δ^2) := by
  classical
  let μ := (C.card:ℝ)*(j:ℝ)/A.card
  let Ω := A.powersetCard j
  let bad := Ω.filter (fun S ↦ (C ∩ S).card ≤ D ∨ (S \ C).card ≤ D ∨
    (C \ S).card ≤ D ∨ (A \ (C ∪ S)).card ≤ D)
  let tail := Ω.filter (fun S ↦ δ ≤ |((C ∩ S).card:ℝ)-μ|)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hμ
  have hsub : bad ⊆ tail := by
    intro S hb
    obtain ⟨hs,hb⟩ := mem_filter.mp hb
    obtain ⟨hsA,hsj⟩ := mem_powersetCard.mp hs
    have hcS : ((S \ C).card:ℝ) = (j:ℝ)-(C ∩ S).card := by
      have h := card_sdiff_add_card_inter S C
      rw [inter_comm,hsj] at h
      have h' : ((S \ C).card:ℝ)+(C ∩ S).card = j := by exact_mod_cast h
      linarith
    have hCs : ((C \ S).card:ℝ) = (C.card:ℝ)-(C ∩ S).card := by
      have h : ((C \ S).card:ℝ)+(C ∩ S).card = C.card := by
        exact_mod_cast card_sdiff_add_card_inter C S
      linarith
    have hA : ((A \ (C ∪ S)).card:ℝ) = (A.card:ℝ)-C.card-j+(C ∩ S).card := by
      have hCS : C ∪ S ⊆ A := union_subset hC hsA
      have h := card_sdiff_add_card_inter A (C ∪ S)
      have hi : A ∩ (C ∪ S) = C ∪ S := inter_eq_right.mpr hCS
      rw [hi] at h
      have h' : ((A \ (C ∪ S)).card:ℝ)+(C ∪ S).card = A.card := by exact_mod_cast h
      have h'' : ((C ∪ S).card:ℝ)+(C ∩ S).card = C.card+j := by
        exact_mod_cast (show (C ∪ S).card+(C ∩ S).card = C.card+j from
          (card_union_add_card_inter C S).trans (congrArg (C.card+·) hsj))
      linarith
    refine mem_filter.mpr ⟨hs, ?_⟩
    rcases hb with ha|ha|ha|ha
    · have h : ((C ∩ S).card:ℝ) ≤ D := by exact_mod_cast ha
      exact (show δ ≤ -(((C ∩ S).card:ℝ)-μ) by linarith).trans (neg_le_abs _)
    · have h : ((S \ C).card:ℝ) ≤ D := by exact_mod_cast ha
      exact (show δ ≤ ((C ∩ S).card:ℝ)-μ by linarith).trans (le_abs_self _)
    · have h : ((C \ S).card:ℝ) ≤ D := by exact_mod_cast ha
      exact (show δ ≤ ((C ∩ S).card:ℝ)-μ by linarith).trans (le_abs_self _)
    · have h : ((A \ (C ∪ S)).card:ℝ) ≤ D := by exact_mod_cast ha
      exact (show δ ≤ -(((C ∩ S).card:ℝ)-μ) by linarith).trans (neg_le_abs _)
  have hc : (bad.card:ℝ) ≤ tail.card := by exact_mod_cast card_le_card hsub
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans (shuffle_chebyshev hC hj hn hδ)

#print axioms shuffle_four_counts
end
end KiwiLean.P6b.TwoPart
