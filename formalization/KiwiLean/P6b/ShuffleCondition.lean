import KiwiLean.P6b.ShuffleGood

/-! Forcing a fixed prefix/suffix loses at most one global bad-event mass. -/
namespace KiwiLean.P6b.TwoPart
open Finset
noncomputable section

variable {V : Type} [DecidableEq V]

open Classical in
theorem shuffle_forced_good {A B : Finset V} (hB : B ⊆ A)
    {j : ℕ} (hj : B.card ≤ j) (hn : j ≤ A.card)
    (bad : Finset (Finset V)) :
    ((j.choose B.card:ℕ):ℝ)/(A.card.choose B.card:ℝ) -
        (bad.card:ℝ)/(A.card.choose j:ℝ) ≤
      (((A.powersetCard j).filter (fun S ↦ B ⊆ S ∧ S ∉ bad)).card:ℝ) /
        (A.card.choose j:ℝ) := by
  classical
  let Ω := A.powersetCard j
  let F := Ω.filter (fun S ↦ B ⊆ S)
  let G := Ω.filter (fun S ↦ B ⊆ S ∧ S ∉ bad)
  have hc : F.card = (A.card-B.card).choose (j-B.card) :=
    card_filter_powersetCard_subset B A j hB hj
  have hw : (0:ℝ) < A.card.choose j := by exact_mod_cast Nat.choose_pos hn
  have hu : (0:ℝ) < A.card.choose B.card := by exact_mod_cast Nat.choose_pos (hj.trans hn)
  have hP : (F.card:ℝ)/(A.card.choose j:ℝ) = (j.choose B.card:ℝ)/(A.card.choose B.card:ℝ) := by
    rw [hc,div_eq_div_iff hw.ne' hu.ne']
    have H := Nat.choose_mul (n := A.card) (k := j) (s := B.card) hj
    exact_mod_cast (show (A.card-B.card).choose (j-B.card)*A.card.choose B.card =
      j.choose B.card*A.card.choose j by rw [mul_comm _ (A.card.choose B.card),← H,mul_comm])
  have hs : F ⊆ G ∪ bad := by
    intro S h
    obtain ⟨hb,hf⟩ := mem_filter.mp h
    by_cases hS : S ∈ bad
    · exact mem_union_right _ hS
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,hf,hS⟩)
  have hq : (F.card:ℝ) ≤ (G.card:ℝ)+bad.card := by
    exact_mod_cast (card_le_card hs).trans (card_union_le G bad)
  rw [← hP,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) hw.le

#print axioms shuffle_forced_good
end
end KiwiLean.P6b.TwoPart
