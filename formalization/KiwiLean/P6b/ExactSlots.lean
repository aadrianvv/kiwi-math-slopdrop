import KiwiLean.P6b.ExactViolation

/-! Two-chain shuffles encoded by the slots of their first chain.
The pair x_i < y_{t-j+1} fails iff fewer than i first-chain slots occur
in the prefix of length t-j+i. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

def shuffles (s t : ℕ) := (range (s+t)).powersetCard s

def failed (s t i j : ℕ) : Finset (Finset ℕ) :=
  (shuffles s t).filter fun X ↦ (X ∩ range (t-j+i)).card < i

theorem card_shuffles (s t : ℕ) : (shuffles s t).card = (s+t).choose s := by
  rw [shuffles,card_powersetCard,card_range]

variable {s t i j : ℕ} {X : Finset ℕ}

theorem mem_shuffles : X ∈ shuffles s t ↔ X ⊆ range (s+t) ∧ X.card = s := by
  rw [shuffles,mem_powersetCard]

theorem mem_failed : X ∈ failed s t i j ↔
    X ∈ shuffles s t ∧ (X ∩ range (t-j+i)).card < i := by
  rw [failed,mem_filter]

private theorem prefix_split {U L : Finset ℕ} (hL : L ⊆ U) :
    (X ∩ L).card + ((U \ X) ∩ L).card = L.card := by
  have he : (U \ X) ∩ L = L \ X := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hL h.1,h.2⟩,h.1⟩⟩
  rw [he,inter_comm X,card_inter_add_card_sdiff]

theorem failed_suffix (hX : X ∈ shuffles s t) (hi : i ≤ s) (hj : j ≤ t) :
    X ∈ failed s t i j ↔ ((range (s+t) \ X) \ range (t-j+i)).card < j := by
  have hL : range (t-j+i) ⊆ range (s+t) := range_mono (by omega)
  have he := prefix_split (X := X) hL
  rw [card_range] at he
  have hc := card_inter_add_card_sdiff (range (s+t) \ X) (range (t-j+i))
  have hh := card_sdiff_of_subset (mem_shuffles.mp hX).1
  rw [card_range,(mem_shuffles.mp hX).2] at hh
  rw [mem_failed,and_iff_right hX]
  omega

theorem failed_first (hj : 1 ≤ j) (ht : j ≤ t) (s : ℕ) :
    (failed s t 1 j).card = (s+j-1).choose (j-1) := by
  have he : failed s t 1 j = (Ico (t-j+1) (s+t)).powersetCard s := by
    ext X
    rw [mem_failed,mem_shuffles,mem_powersetCard]
    constructor
    · rintro ⟨⟨hX,hc⟩,hsmall⟩
      refine ⟨?_,hc⟩
      intro x hx
      refine mem_Ico.mpr ⟨?_,mem_range.mp (hX hx)⟩
      by_contra! h
      have hh := card_pos.mpr (show (X ∩ range (t-j+1)).Nonempty from
        ⟨x,mem_inter.mpr ⟨hx,mem_range.mpr h⟩⟩)
      omega
    · rintro ⟨hX,hc⟩
      refine ⟨⟨fun x hx ↦ mem_range.mpr (mem_Ico.mp (hX hx)).2,hc⟩,?_⟩
      have ho : X ∩ range (t-j+1) = ∅ := by
        ext x
        simp only [mem_inter,mem_range,notMem_empty,iff_false]
        exact fun h ↦ (mem_Ico.mp (hX h.1)).1.not_gt h.2
      rw [ho,card_empty]
      exact Nat.one_pos
  rw [he,card_powersetCard,Nat.card_Ico,show s+t-(t-j+1) = s+j-1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem failed_last (hi : 1 ≤ i) (hs : i ≤ s) (ht : 1 ≤ t) :
    (failed s t i 1).card = (t+i-1).choose (i-1) := by
  let U := range (s+t)
  let L := range (t-1+i)
  have hL : L ⊆ U := range_mono (by omega)
  have h : (failed s t i 1).card = (L.powersetCard t).card := by
    refine card_bij (fun X _ ↦ U \ X) ?_ ?_ ?_
    · intro X hX
      have hx := (mem_failed.mp hX).1
      have he := (failed_suffix hx hs ht).mp hX
      refine mem_powersetCard.mpr ⟨sdiff_eq_empty_iff_subset.mp
        (card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))),?_⟩
      unfold U
      rw [card_sdiff_of_subset (mem_shuffles.mp hx).1,card_range,(mem_shuffles.mp hx).2]
      omega
    · intro X hX Y hY he
      have hx := (mem_shuffles.mp (mem_failed.mp hX).1).1
      have hy := (mem_shuffles.mp (mem_failed.mp hY).1).1
      exact (Finset.sdiff_sdiff_eq_self hx).symm.trans ((congrArg (fun Z ↦ U \ Z) he).trans
        (Finset.sdiff_sdiff_eq_self hy))
    · intro Y hY
      obtain ⟨hy,hc⟩ := mem_powersetCard.mp hY
      have hu := hy.trans hL
      have hx : U \ Y ∈ shuffles s t := by
        refine mem_shuffles.mpr ⟨sdiff_subset,?_⟩
        rw [card_sdiff_of_subset hu,hc]
        unfold U
        rw [card_range]
        omega
      refine ⟨U \ Y,(failed_suffix hx hs ht).mpr ?_,Finset.sdiff_sdiff_eq_self hu⟩
      change ((U \ (U \ Y)) \ L).card < 1
      rw [Finset.sdiff_sdiff_eq_self hu,sdiff_eq_empty_iff_subset.mpr hy,card_empty]
      exact Nat.one_pos
  rw [h,card_powersetCard]
  unfold L
  rw [card_range,show t-1+i=t+i-1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

theorem violation_exact (s : ℕ) (hj : 1 ≤ j) (ht : j ≤ t) :
    ((failed s t 1 j).card:ℝ)/(shuffles s t).card = violation s t j := by
  rw [failed_first hj ht,card_shuffles,violation]

/-- Encode each violation by a set of first-chain slots of size i-1
covering the prefix and a set of second-chain slots of size j-1
covering the suffix. These two sets determine the whole word. -/
theorem failed_bound (hi : 1 ≤ i) (hs : i ≤ s) (hj : 1 ≤ j) (ht : j ≤ t) :
    (failed s t i j).card ≤ (s+t).choose (i-1) * (s+t).choose (j-1) := by
  let U := range (s+t)
  let L := range (t-j+i)
  let C := (U.powersetCard (i-1)) ×ˢ (U.powersetCard (j-1))
  let decode (P : Finset ℕ × Finset ℕ) := P.1 ∪ ((U \ L) \ P.2)
  have hsub : failed s t i j ⊆ C.image decode := by
    intro X hX
    obtain ⟨hx,hsmall⟩ := mem_failed.mp hX
    obtain ⟨hu,hc⟩ := mem_shuffles.mp hx
    have hh := (failed_suffix hx hs ht).mp hX
    have hY : (U \ X).card = t := by
      unfold U
      rw [card_sdiff_of_subset hu,card_range,hc]
      omega
    obtain ⟨A,hA,hA',ha⟩ := exists_subsuperset_card_eq
      (show X ∩ L ⊆ X from inter_subset_left) (show (X ∩ L).card ≤ i-1 by
        unfold L; omega) (by omega)
    obtain ⟨B,hB,hB',hb⟩ := exists_subsuperset_card_eq
      (show (U \ X) \ L ⊆ U \ X from sdiff_subset) (show ((U \ X) \ L).card ≤ j-1 by
        unfold U L; omega) (by omega)
    refine mem_image.mpr ⟨(A,B),mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨hA'.trans hu,ha⟩,mem_powersetCard.mpr ⟨hB'.trans sdiff_subset,hb⟩⟩,?_⟩
    ext x
    change x ∈ A ∪ ((U \ L) \ B) ↔ x ∈ X
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (ha'|⟨⟨hu',hl⟩,hb'⟩)
      · exact hA' ha'
      · by_contra hn
        exact hb' (hB (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu',hn⟩,hl⟩))
    · intro hx'
      by_cases hl : x ∈ L
      · exact Or.inl (hA (mem_inter.mpr ⟨hx',hl⟩))
      · exact Or.inr ⟨⟨hu hx',hl⟩,fun hn ↦ (mem_sdiff.mp (hB' hn)).2 hx'⟩
  refine (card_le_card hsub).trans (card_image_le.trans_eq ?_)
  unfold C U
  rw [card_product,card_powersetCard,card_powersetCard,card_range]

#print axioms violation_exact
#print axioms failed_last
#print axioms failed_bound
end
end KiwiLean.P6b.Exact
