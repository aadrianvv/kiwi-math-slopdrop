import KiwiLean.R412.AnchorPacking

/-!
# R412: the exterior-counting principle

Any collection of selected anchors of diameter strictly less than the
net scale contains at most 804 members. There is at most one primary
between its extreme sites. Primaries outside the interval can add
points only in the two end windows, and there is one added endpoint.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold.AnchorOrder

variable {X J : Type*} [Fintype J] {W : RawNet X J} {D ε : ℝ} (H : AnchorOrder W D ε)

def Spaced := ∀ i j, i ≠ j → 32*D ≤ |H.pos i - H.pos j|

theorem step (h : H.Spaced) {i j : J} (hne : i ≠ j) (hij : H.pos i ≤ H.pos j) :
    H.pos i + 10*D < H.pos j := by
  have hh := h j i hne.symm
  rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hh
  linarith [H.unit_pos]

theorem ordered_sites (h : H.Spaced) {i j k : J}
    (hij : H.pos i ≤ H.pos j) (hjk : H.pos j ≤ H.pos k) :
    max (pdist H.metric (H.site i) (H.site j)) (pdist H.metric (H.site j) (H.site k)) ≤
      pdist H.metric (H.site i) (H.site k) := by
  by_cases he : i = j
  · subst i
    rw [pdist_zero]
    exact max_le (pdist_nn ..) le_rfl
  by_cases hf : j = k
  · subst k
    rw [pdist_zero]
    exact max_le le_rfl (pdist_nn ..)
  exact H.ordered _ _ _ (H.step h he hij) (H.step h hf hjk)

theorem primary_unique (h : H.Spaced) (i j : J)
    (hd : pdist H.metric (H.site i) (H.site j) < ε) :
    ∃ p, ∀ q ∈ H.primary, H.pos i ≤ H.pos q → H.pos q ≤ H.pos j → q = p := by
  by_cases hh : ∃ p ∈ H.primary, H.pos i ≤ H.pos p ∧ H.pos p ≤ H.pos j
  · obtain ⟨p,hp,hpl,hph⟩ := hh
    refine ⟨p,fun q hq hql hqh => ?_⟩
    by_contra hne
    have hu := H.separated q hq p hp hne
    rcases le_total (H.pos q) (H.pos p) with hl|hl
    · have h1 := (max_le_iff.mp (H.ordered_sites h hql hl)).2
      have h2 := (max_le_iff.mp (H.ordered_sites h hpl hph)).1
      exact hd.not_ge (hu.trans (h1.trans h2))
    · rw [pdist_sym] at hu
      have h1 := (max_le_iff.mp (H.ordered_sites h hpl hl)).2
      have h2 := (max_le_iff.mp (H.ordered_sites h hql hqh)).1
      exact hd.not_ge (hu.trans (h1.trans h2))
  · exact ⟨i,fun q hq hl hh' => (hh ⟨q,hq,hl,hh'⟩).elim⟩

theorem cluster_card (F : Finset J)
    (hd : ∀ i ∈ F, ∀ j ∈ F, pdist H.metric (H.site i) (H.site j) < ε) :
    F.card ≤ 804 := by
  rcases H.spacing with h|h
  · exact (card_le_univ _).trans (h.trans (by decide))
  rcases F.eq_empty_or_nonempty with h0|hn
  · simp [h0]
  obtain ⟨i,hi,hl⟩ := F.exists_min_image H.pos hn
  obtain ⟨j,hj,hu⟩ := F.exists_max_image H.pos hn
  obtain ⟨p,hp⟩ := H.primary_unique h i j (hd i hi j hj)
  have hc : F ⊆ H.window (H.pos i) ∪ H.window (H.pos j) ∪
      (H.window (H.pos p) ∪ H.window (H.pos H.terminal)) := by
    intro k hk
    obtain ⟨q,hq,hkq⟩ := H.expanded k
    change |H.pos k - H.pos q| ≤ 3200*D at hkq
    rcases mem_insert.mp hq with rfl|hq
    · exact mem_union_right _ (mem_union_right _ (H.mem_window.mpr hkq))
    rcases lt_or_ge (H.pos q) (H.pos i) with hqi|hqi
    · apply mem_union_left
      apply mem_union_left
      rw [H.mem_window,abs_of_nonneg (sub_nonneg.mpr (hl k hk))]
      linarith [(abs_le.mp hkq).2]
    rcases lt_or_ge (H.pos j) (H.pos q) with hjq|hjq
    · apply mem_union_left
      apply mem_union_right
      rw [H.mem_window,abs_of_nonpos (sub_nonpos.mpr (hu k hk))]
      linarith [(abs_le.mp hkq).1]
    rw [hp q hq hqi hjq] at hkq
    exact mem_union_right _ (mem_union_left _ (H.mem_window.mpr hkq))
  have hb (x y : ℝ) : (H.window x ∪ H.window y).card ≤ 402 :=
    (card_union_le _ _).trans (Nat.add_le_add (H.window_card _) (H.window_card _))
  exact (card_le_card hc).trans ((card_union_le _ _).trans (Nat.add_le_add (hb _ _) (hb _ _)))

end KiwiLean.R412.Threshold.AnchorOrder
