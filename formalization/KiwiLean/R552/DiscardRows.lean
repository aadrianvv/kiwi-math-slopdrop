import KiwiLean.R552.CandidateRows
import KiwiLean.R552.PartnerVacancy

/-!
# Costs of the directed exclusions after reassignment

Use actual matching-dependent counts throughout. Charging first-end
failures and then reversing orientation avoids any independence
claim about the two ends of an edge.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {q d : ℕ} {a b : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {ε K L x : ℝ}

def lossRows (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (M : State (Vert q d)) :=
  pairs (free M) (incompatible G (shift B M)) ∪
    (stars G (bothBad B M) ∪ pairs (affected G B M \ B) (incompatible G (shift B M)))

def freeLoad (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj] (M : State (Vert q d)) : ℝ :=
  ∑ a ∈ free M, load G a

def badNeighbors (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (M : State (Vert q d)) : ℝ :=
  ∑ a ∈ B, (freeDegree G M a:ℝ)

lemma first_cost (B : Finset (Vert q d)) (M : State (Vert q d)) :
    ((pairs (free M) (incompatible G (shift B M))).card:ℝ) ≤
      freeLoad G M + badNeighbors G B M := by
  let A := pairs (free M) (incompatible G side)
  let C := pairs B (freeNeighbors G M)
  have he : pairs (free M) (incompatible G (shift B M)) ⊆ A ∪ C.image Prod.swap := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_pairs.mp hp
    obtain ⟨hab,h⟩ := (mem_incompatible G).mp hb
    by_cases h' : p.2 ∈ B
    · exact mem_union_right _ (mem_image.mpr
        ⟨p.swap,mem_pairs.mpr ⟨h',(mem_freeNeighbors G).mpr ⟨ha,hab.symm⟩⟩,Prod.swap_swap p⟩)
    rw [shift_free B ha,shift_good M h'] at h
    exact mem_union_left _ (mem_pairs.mpr ⟨ha,(mem_incompatible G).mpr ⟨hab,h⟩⟩)
  have hc := (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))
  have hr := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_add,show A = pairs (free M) (incompatible G side) by rfl,
    show C = pairs B (freeNeighbors G M) by rfl,card_pairs_real _ (incompatible G side),
    card_pairs_real _ (freeNeighbors G M)] at hr
  exact hr

lemma good_row_cost (B : Finset (Vert q d)) (M : State (Vert q d))
    (ha : a ∉ B) :
    ((incompatible G (shift B M) a).card:ℝ) ≤ load G a + B.card := by
  have he : incompatible G (shift B M) a ⊆ incompatible G side a ∪ B := by
    intro b hb
    by_cases h : b ∈ B
    · exact mem_union_right _ h
    rw [mem_incompatible,shift_good M ha,shift_good M h] at hb
    exact mem_union_left _ ((mem_incompatible G).mpr hb)
  unfold load
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

lemma affected_cost (hM : IsMatching G M) (he : 0 ≤ ε)
    (hg : ∀ a ∉ B, load G a ≤ ε*d) :
    ((pairs (affected G B M \ B) (incompatible G (shift B M))).card:ℝ) ≤
      (B.card + 2*selectedCount G M) * (ε*d+B.card) := by
  rw [card_pairs_real]
  refine (sum_le_size (L := ε*d + B.card) ?_).trans ?_
  · intro a ha
    have hh := (mem_sdiff.mp ha).2
    exact (good_row_cost B M hh).trans (add_le_add_left (hg a hh) _)
  · exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (affected_le B hM)) (by positivity)

lemma loss_bound (hr : G.IsRegularOfDegree d) (hM : IsMatching G M)
    (he : 0 ≤ ε) (hg : ∀ a ∉ B, load G a ≤ ε*d) :
    ((lossRows G B M).card:ℝ) ≤
      freeLoad G M + badNeighbors G B M + ((d:ℝ) * (bothBad B M).card +
        (B.card + 2*selectedCount G M) * (ε*d+B.card)) := by
  have hs : ((stars G (bothBad B M)).card:ℝ) = d * ((bothBad B M).card:ℝ) := by
    simp only [stars,card_pairs_real,G.card_neighborFinset_eq_degree,hr.degree_eq,
      sum_const,nsmul_eq_mul,mul_comm]
  unfold lossRows
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  refine add_le_add (first_cost B M) ((Nat.cast_le.mpr (card_union_le _ _)).trans ?_)
  rw [Nat.cast_add,hs]
  exact add_le_add_right (affected_cost hM he hg) _

lemma feasible_end (hM : IsMatching G M) {p : Vert q d × Vert q d}
    (hp : p ∈ directed G (shift B M)) (hs : p ∉ lossRows G B M) :
    p.1 ∉ free M ∧ mate M p.1 ∉ B ∧ shift B M p.1 = bar (side (mate M p.1)) := by
  have hb := (mem_pairs.mp hp).2
  have ha : p.1 ∉ free M := fun hf => hs <| mem_union_left _ (mem_pairs.mpr ⟨hf,hb⟩)
  have hg (ha' : p.1 ∉ B) : p.1 ∉ affected G B M :=
    fun ht => hs <| mem_union_right _ (mem_union_right _
      (mem_pairs.mpr ⟨mem_sdiff.mpr ⟨ht,ha'⟩,hb⟩))
  have hm : mate M p.1 ∉ B := by
    intro ht
    by_cases h : p.1 ∈ B
    · exact hs <| mem_union_right _ (mem_union_left _
        (mem_pairs.mpr ⟨mem_filter.mpr ⟨h,ha,ht⟩,(mem_filter.mp hb).1⟩))
    exact hg h (mem_union_left _ (mem_image.mpr ⟨mate M p.1,ht,mate_involution hM _⟩))
  refine ⟨ha,hm,?_⟩
  by_cases h : p.1 ∈ B
  · exact ite_eq_left ⟨h,hm⟩
  rw [shift_good M h,eq_comm,bar_flip]
  by_contra hn
  exact hg h (wrong_selected (p := (p.1,mate M p.1)) ((wrong_side G).mp
    ((mem_incompatible G).mpr ⟨mate_adj hM ha,hn⟩)) (mate_edge ha))

#print axioms loss_bound
#print axioms feasible_end
end KiwiLean.R552.High
