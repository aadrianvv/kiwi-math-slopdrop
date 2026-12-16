import KiwiLean.R412.LabelVariation

/-!
# R412: the varying profiles of a short window

Discard the two narrow end strips and the sites within one tenth of
the net scale of either extremal observation. Every remaining site
makes a full signed transition. All the other summands have the
correct weak sign, so these transitions are paid by the normalized
sum on this same net.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Threshold.AnchorOrder

variable {X J I : Type*} [Fintype J] {W : RawNet X J} {D ε s K t : ℝ} (H : AnchorOrder W D ε)
  {A : Family I X} {S : Finset X} {x y : X}

theorem full_transition (hs : 0 ≤ s) (he : 0 < ε) (hk : 0 < K)
    (hb : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (W.value j) ≤ 2*K)
    {j : J} (hl : H.ρ x + 10*D < H.pos j) (hr : H.pos j + 10*D < H.ρ y)
    (hx : ε/10 ≤ pdist H.metric (H.site j) x) (hy : ε/10 ≤ pdist H.metric (H.site j) y) :
    9*s*ε/50 ≤ (A.net W hs he K).beta j y - (A.net W hs he K).beta j x := by
  apply (A.budget W.left (hb j)).full_jump hs he hk
  · rw [H.signed_left j x hl]
    linarith
  · rw [H.signed_right j y hr]
    exact hy

theorem interior_count (hs : 0 < s) (he : 0 < ε) (hk : 0 < K) (ht : 0 ≤ t)
    (hb : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (W.value j) ≤ 2*K)
    (hx : x ∈ S) (hy : y ∈ S)
    (hg : oscillation S (A.net W hs.le he K).gamma ≤ 4*t)
    (T : Finset J)
    (hl : ∀ i ∈ T, H.ρ x + 10*D < H.pos i)
    (hr : ∀ i ∈ T, H.pos i + 10*D < H.ρ y)
    (hu : ∀ i ∈ T, ε/10 ≤ pdist H.metric (H.site i) x)
    (hv : ∀ i ∈ T, ε/10 ≤ pdist H.metric (H.site i) y) :
    (T.card : ℝ) ≤ 4*t*W.norm/(9*s*ε/50) := by
  let N := A.net W hs.le he K
  have hw : 0 < W.norm := N.norm_pos
  rcases T.eq_empty_or_nonempty with h0|hn
  · rw [h0,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨j,hj⟩ := hn
  have hxy : H.ρ x + 10*D < H.ρ y := by linarith [hl j hj,hr j hj,H.unit_pos]
  have hmono (k : J) : N.beta k x ≤ N.beta k y :=
    (A.marking W.left (W.value k)).beta_mono hs.le he K (H.increasing k x y hxy)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ _ ∈ T, 9*s*ε/50 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, (N.beta i y - N.beta i x) := sum_le_sum fun i hi =>
      H.full_transition hs.le he hk hb (hl i hi) (hr i hi) (hu i hi) (hv i hi)
    _ ≤ ∑ i, (N.beta i y - N.beta i x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sub_nonneg.mpr (hmono i)
    _ = (N.gamma y - N.gamma x) * N.norm := (N.gamma_normalize y x).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sub_le_osc N.gamma hy hx).trans hg) hw.le

theorem center_count (hs : 0 < s) (he : 0 < ε) (hk : 0 < K) (ht : 0 ≤ t)
    (hb : ∀ j, ∑ i ∈ A.labels, A.mass i * oscillation (A.points i) (W.value j) ≤ 2*K)
    (hx : x ∈ S) (hy : y ∈ S)
    (hg : oscillation S (A.net W hs.le he K).gamma ≤ 4*t)
    (F : Finset J)
    (hf : ∀ i ∈ F, H.ρ x - 10*D ≤ H.pos i ∧ H.pos i ≤ H.ρ y + 10*D) :
    (F.card : ℝ) ≤ 8 + (8 + (804 + (804 + 4*t*W.norm/(9*s*ε/50)))) := by
  have hd := H.unit_pos
  apply split_count _ (fun i => H.pos i ≤ H.ρ x + 10*D)
  · intro T ht hl
    simpa only [mul_one] using H.span_card (a := H.ρ x - 10*D) (b := H.ρ x + 10*D) T
      (Δ := 1) le_rfl (by linarith) (by linarith) (fun i hi => ⟨(hf i (ht hi)).1,hl i hi⟩)
  intro L hL hl
  apply split_count _ (fun i => H.ρ y ≤ H.pos i + 10*D)
  · intro T hT hh
    simpa only [mul_one] using H.span_card (a := H.ρ y - 10*D) (b := H.ρ y + 10*D) T
      (Δ := 1) le_rfl (by linarith) (by linarith)
      (fun i hi => ⟨by linarith [hh i hi],(hf i (hL (hT hi))).2⟩)
  intro R hR hr
  apply split_count _ (fun i => pdist H.metric (H.site i) x ≤ ε/10)
  · intro T _ hc
    exact_mod_cast H.close_card x hc
  intro U hU hu
  apply split_count _ (fun i => pdist H.metric (H.site i) y ≤ ε/10)
  · intro T _ hc
    exact_mod_cast H.close_card y hc
  intro V hV hv
  exact H.interior_count hs he hk ht hb hx hy hg V
    (fun i hi => lt_of_not_ge (hl i (hR (hU (hV hi)))))
    (fun i hi => lt_of_not_ge (hr i (hU (hV hi))))
    (fun i hi => le_of_not_ge (hu i (hV hi)))
    (fun i hi => le_of_not_ge (hv i hi))

end KiwiLean.R412.Threshold.AnchorOrder
