module
public import KiwiLean.Wave9_6Cleanup
public import KiwiLean.Wave9_6SmallSplit
public import KiwiLean.Wave9_6MatchingSplit

@[expose] public section
namespace KiwiLean.Wave9_6
open Finset
noncomputable section

/-- The three-part branch is only needed when all private parts survive the missing-degree loss. -/
def LargeThreeBound : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : ColourGraph V) (S : Finset V)
    (σ : Equiv.Perm (Fin 3)) (P : ThreeParts G S σ) (b : ℕ), G.HasMissingBound b →
    (∀ i, 2*b+2 < (P.part i).card) →
    ∃ C D M, EligiblePair G C D ∧ IsMatching (componentUnion G C D) M ∧
      S.card ≤ 3*M.card+40*b+40

theorem local_matching_of_large_three (ht : LargeThreeBound) : LocalMatchingAsymptotic := by
  classical
  unfold LocalMatchingAsymptotic
  intro h hh
  refine ⟨120*h,120*h,by omega,?_⟩
  intro V _ _ G b hb hL hD
  have hr : 0 < Fintype.card V := by omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp hr
  have hb' : 120*b ≤ Fintype.card V := by nlinarith only [hD, Nat.mul_le_mul_right b (show 120 ≤ 120*h by omega)]
  have hround : 60*b+60 ≤ Fintype.card V / h := by
    apply (Nat.le_div_iff_mul_le hh).2
    nlinarith only [hD,hL]
  obtain ⟨σ,S,hS,hu|hs|ht'⟩ := reduced_graph_label_patterns G hb
  · obtain ⟨C,D,M,he,hm,hn⟩ := universal_label_matching G hb S σ (by omega) hu
    exact ⟨C,D,M,he,hm,by omega⟩
  all_goals
    suffices hthree : ∀ (R : Finset V), Fintype.card V ≤ R.card+6*b+2 →
        ThreeLabelPattern (fun x => componentLabel G x ∘ σ) R →
        ∃ C D M, EligiblePair G C D ∧ IsMatching (componentUnion G C D) M ∧
          Fintype.card V ≤ 3*M.card + Fintype.card V/h by
      first
      | exact hthree S (by omega) ht'
      | obtain ⟨P,hp⟩ | ⟨R,_,hr',hR⟩ := split_pattern_or_three_after_loss G S σ (2*b+2) hs
        · obtain ⟨C,D,M,he,hm,_,hn⟩ := split_eligible_matching G hb P hp
          exact ⟨C,D,M,he,hm,by omega⟩
        · exact hthree R (by omega) hR
    intro R hR hp
    rcases three_label_parts G R σ hp with hu | hP
    · obtain ⟨C,D,M,he,hm,hn⟩ := universal_label_matching G hb R σ (by omega) hu
      exact ⟨C,D,M,he,hm,by omega⟩
    obtain ⟨P⟩ := hP
    by_cases hall : ∀ i, 2*b+2 < (P.part i).card
    · obtain ⟨C,D,M,he,hm,hn⟩ := ht V G R σ P b hb hall
      exact ⟨C,D,M,he,hm,by omega⟩
    push Not at hall
    obtain ⟨i,hi⟩ := hall
    have hsub : R \ P.part i ⊆ (P.main i).on G univ := by
      intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      exact ColourComponent.mem_on.mpr ⟨mem_univ _, (P.in_main i x hx).2 hx'⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset (P.inside i)] at hc
    obtain ⟨C,D,M,he,hm,_,hn⟩ := near_spanning_eligible_matching G hb (P.main i) (by omega)
    exact ⟨C,D,M,he,hm,by omega⟩

#print axioms local_matching_of_large_three
end
end KiwiLean.Wave9_6
