import KiwiLean.R412.SmallClusters

/-!
# R412: the exterior part of each net is bounded

At a varying anchor strictly left of a finite set, a signed value
falls short of the positive threshold. Every later exterior anchor
is between this site and that observed point. The order constraint
therefore bounds the diameter of all left exterior sites. There is
a symmetric assertion for the right exterior.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold

variable {X J I : Type*} [Fintype J] {W : RawNet X J} {D ε s K : ℝ} {S : Finset X}

namespace Family

variable (A : Family I X) (W : RawNet X J) {hs : 0 ≤ s} {he : 0 < ε} {j : J}

theorem varies_right (hv : j ∈ (A.net W hs he K).varying S) :
    ∃ x ∈ S, W.value j x < ε/10 := by
  by_contra! h
  let T := A.marking W.left (W.value j)
  have heq (x : X) (hx : x ∈ S) :
      (A.net W hs he K).beta j x = T.beta s ε K (ε/10) :=
    congrArg (s * ·) ((T.mesh (show -ε/10 ≤ ε/10 by linarith)).above (h x hx))
  apply (mem_filter.mp hv).2.not_ge
  exact osc_le le_rfl fun x hx y hy => by rw [heq x hx,heq y hy,sub_self]

theorem varies_left (hv : j ∈ (A.net W hs he K).varying S) :
    ∃ x ∈ S, -ε/10 < W.value j x := by
  by_contra! h
  let T := A.marking W.left (W.value j)
  have heq (x : X) (hx : x ∈ S) : (A.net W hs he K).beta j x = s*0 :=
    congrArg (s * ·) ((T.mesh (show -ε/10 ≤ ε/10 by linarith)).below (h x hx))
  apply (mem_filter.mp hv).2.not_ge
  exact osc_le le_rfl fun x hx y hy => by rw [heq x hx,heq y hy,sub_self]

end Family

namespace AnchorOrder

variable (H : AnchorOrder W D ε) {A : Family I X} {hs : 0 ≤ s} {he : 0 < ε} {F : Finset J}

theorem ordered_cluster
    (hc : H.Spaced → ∀ i ∈ F, ∀ j ∈ F, i ≠ j → H.pos i ≤ H.pos j →
      pdist H.metric (H.site i) (H.site j) < ε) : F.card ≤ 804 := by
  rcases H.spacing with h|h
  · exact (card_le_univ _).trans (h.trans (by decide))
  apply H.cluster_card
  intro i hi j hj
  by_cases hh : i = j
  · rw [hh,pdist_zero]
    exact H.scale_pos
  rcases le_total (H.pos i) (H.pos j) with hl|hl
  · exact hc h i hi j hj hh hl
  · rw [pdist_sym]
    exact hc h j hj i hi (Ne.symm hh) hl

theorem exterior_left (hv : F ⊆ (A.net W hs he K).varying S)
    (hl : ∀ i ∈ F, ∀ x ∈ S, H.pos i + 10*D < H.ρ x) :
    F.card ≤ 804 := by
  apply H.ordered_cluster
  intro h i hi j hj hne hij
  obtain ⟨x,hx,hx'⟩ := A.varies_right W (hv hi)
  rw [H.signed_right i x (hl i hi x hx)] at hx'
  have ht := (max_le_iff.mp
    (H.ordered _ _ x (H.step h hne hij) (hl j hj x hx))).1
  linarith

theorem exterior_right (hv : F ⊆ (A.net W hs he K).varying S)
    (hr : ∀ i ∈ F, ∀ x ∈ S, H.ρ x + 10*D < H.pos i) :
    F.card ≤ 804 := by
  apply H.ordered_cluster
  intro h i hi j hj hne hij
  obtain ⟨x,hx,hx'⟩ := A.varies_left W (hv hj)
  rw [H.signed_left j x (hr j hj x hx),pdist_sym] at hx'
  have ht := (max_le_iff.mp
    (H.ordered x _ _ (hr i hi x hx) (H.step h hne hij))).2
  linarith

theorem close_card (x : X) (hc : ∀ i ∈ F, pdist H.metric (H.site i) x ≤ ε/10) :
    F.card ≤ 804 := by
  apply H.cluster_card
  intro i hi j hj
  have hh := pdist_tri H.metric (H.site i) x (H.site j)
  rw [pdist_sym H.metric x _] at hh
  linarith [hc i hi,hc j hj,H.scale_pos]

end AnchorOrder

end KiwiLean.R412.Threshold
