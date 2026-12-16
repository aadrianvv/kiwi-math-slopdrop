import KiwiLean.R412.ExteriorAnchors

/-!
# R412: labels and graph edges have bounded profile multiplicity

The two exterior classes contribute at most 804 sites each. The rest
are packed in the observed coarse span enlarged by 10 D at each end.
This gives the multiplicity needed for normalized sum witnesses and
graph-edge jumps.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X J I : Type*}

theorem split_count (F : Finset J) (p : J → Prop) (a b : ℝ)
    (h₁ : ∀ T ⊆ F, (∀ i ∈ T, p i) → (T.card : ℝ) ≤ a)
    (h₂ : ∀ T ⊆ F, (∀ i ∈ T, ¬p i) → (T.card : ℝ) ≤ b) :
    (F.card : ℝ) ≤ a+b := by
  rw [← card_filter_add_card_filter_not (s := F) p,Nat.cast_add]
  exact add_le_add (h₁ _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)
    (h₂ _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)

namespace AnchorOrder

variable [Fintype J] {W : RawNet X J} {D ε s K : ℝ} (H : AnchorOrder W D ε)
  {A : Family I X} {hs : 0 ≤ s} {he : 0 < ε} {S : Finset X} {a b M : ℝ}

theorem exterior_count (hl : ∀ x ∈ S, a ≤ H.ρ x) (hr : ∀ x ∈ S, H.ρ x ≤ b)
    (hcenter : ∀ T ⊆ (A.net W hs he K).varying S,
      (∀ i ∈ T, a - 10*D ≤ H.pos i ∧ H.pos i ≤ b + 10*D) → (T.card : ℝ) ≤ M) :
    (((A.net W hs he K).varying S).card : ℝ) ≤ 804 + (804 + M) := by
  apply split_count _ (fun i => H.pos i + 10*D < a)
  · intro T ht h
    exact_mod_cast H.exterior_left ht fun i hi x hx => (h i hi).trans_le (hl x hx)
  intro U hu h
  apply split_count _ (fun i => b + 10*D < H.pos i)
  · intro T ht h'
    have hh := H.exterior_right (ht.trans hu) fun i hi x hx =>
      lt_of_le_of_lt (add_le_add_left (hr _ hx) _) (h' i hi)
    exact_mod_cast hh
  intro T ht h'
  apply hcenter T (ht.trans hu)
  exact fun i hi => ⟨by linarith [h i (ht hi)],le_of_not_gt (h' i hi)⟩

theorem label_count (A : Family I X) (hs : 0 ≤ s) (he : 0 < ε) (K : ℝ)
    {Δ : ℝ} (hd : 1 ≤ Δ) (hnorm : 1000000 * Δ ≤ W.norm)
    (hspan : ∀ x ∈ S, ∀ y ∈ S, H.ρ y - H.ρ x ≤ 200*Δ*D) :
    (((A.net W hs he K).varying S).card : ℝ) ≤ W.norm := by
  rcases S.eq_empty_or_nonempty with h|h
  · have hz : (A.net W hs he K).varying S = ∅ := by simp [h,Net.varying,oscillation]
    rw [hz,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨x,hx,hl⟩ := S.exists_min_image H.ρ h
  obtain ⟨y,hy,hr⟩ := S.exists_max_image H.ρ h
  refine le_trans (H.exterior_count (M := 8*Δ) hl hr ?_) (by linarith)
  exact fun T _ ht => H.span_card T hd (by linarith [H.unit_pos,hl y hy])
    (by linarith [hspan x hx y hy]) ht

end AnchorOrder

end KiwiLean.R412.Threshold
