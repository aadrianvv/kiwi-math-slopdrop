import KiwiLean.PermutationCompression.Wave42_6SupportSpace
import KiwiLean.PermutationCompression.Wave42_6Variance

namespace KiwiLean.Wave42_6
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
local notation "E" => EuclideanSpace ℝ α

theorem supportSpace_mean_lower (s : Finset α) (b : α) :
    1-smallOverlapProb s≤compressionMean (supportSpace s b) := by
  rw [← permMean_const (α:=α) 1,smallOverlapProb,← permMean_sub,compressionMean]
  apply permMean_mono
  intro σ
  split_ifs with h
  · rw [sub_self]
    exact norm_nonneg (compression (supportSpace s b) σ)
  · have H : 2≤(overlap s σ).card := by omega
    rw [supportSpace_full_norm_of_two_overlap s b σ H]
    norm_num

theorem worstMean_high_lower (hd : 2≤Fintype.card α) (hp : p ≤ Fintype.card α-1)
    (hμ : 2≤((p+1 : ℕ):ℝ)^2/Fintype.card α) :
    1-4/(((p+1 : ℕ):ℝ)^2/Fintype.card α) ≤ worstMean α p := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset α)) (n:=p+1) (by simp; omega)
  obtain ⟨b,hb⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have HM : overlapMu s=((p+1 : ℕ):ℝ)^2/Fintype.card α := by simp [overlapMu,hs]
  rw [← HM] at hμ ⊢
  have B : BddAbove {z | ∃ W : Submodule ℝ E, admissible W p ∧ z=compressionMean W} :=
    ⟨1,by
      rintro z ⟨W,hW,rfl⟩
      exact (mean_norm_upper hW.2 hd).trans (min_le_left _ _)⟩
  have CH := supportSpace_mean_lower s b
  have HP := smallOverlapProb_le s hd hμ
  have HC : admissible (supportSpace s b) p := by
    refine ⟨?_,supportSpace_centered s b⟩
    rw [supportSpace_dim hb,hs]
    omega
  exact (sub_le_sub_left HP 1).trans (CH.trans (le_csSup B ⟨supportSpace s b,HC,rfl⟩))

theorem worstMean_le_one (hd : 2≤Fintype.card α) :
    worstMean α p≤1 := by
  apply Real.sSup_le
  · rintro z ⟨V,hV,rfl⟩
    exact (mean_norm_upper hV.2 hd).trans (min_le_left _ _)
  · norm_num

#print axioms worstMean_high_lower
end KiwiLean.Wave42_6
