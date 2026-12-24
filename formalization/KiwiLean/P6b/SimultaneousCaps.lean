import KiwiLean.P6b.ScaledProjection
import KiwiLean.P6b.LinkedUpper

/-! Any fixed set of returning points. Their individual caps and all
selected common-neighbor caps are enforced simultaneously on the base.
No independence between neighborhoods is required. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart Finset Filter
open scoped Topology Classical
noncomputable section

variable {V W U I : Type} [Fintype W] [DecidableEq W]

theorem rare_union {T : Type} (B : SimpleGraph W)
    (S : Finset T) (P : T → (W → ℝ) → Prop) (hP : ∀ t, Box.Down (P t)) :
    Box.restrictedVolume B (fun f ↦ ∃ t ∈ S, P t f) ≤
      ∑ t ∈ S, Box.restrictedVolume B (P t) := by
  have hd : Box.Down (fun f ↦ ∃ t ∈ S, P t f) := by
    rintro x y hxy ⟨t,ht,hy⟩
    exact ⟨t,ht,hP t hxy hy⟩
  have ht := tendsto_finsetSum S (fun t _ ↦ Box.restricted_limit B _ (hP t))
  apply le_of_tendsto_of_tendsto' (Box.restricted_limit B _ hd) ht
  intro k
  let R (t : T) := Box.restrictedGrid B (P t) k
  have he : Box.restrictedGrid B (fun f ↦ ∃ t ∈ S, P t f) k ⊆ S.biUnion R := by
    intro z hz
    obtain ⟨hg,t,ht,hf⟩ := (Box.mem_restricted B _).mp hz
    exact mem_biUnion.mpr ⟨t,ht,(Box.mem_restricted B _).mpr ⟨hg,hf⟩⟩
  simp only [div_eq_mul_inv,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card he).trans card_biUnion_le

variable [Fintype V] [DecidableEq V] [Nonempty W] [Fintype U] [DecidableEq U]
  [Fintype I] [DecidableEq I] [Nonempty I]

def tests (F : SimpleGraph U) : Finset (U × U) :=
  univ.filter (fun t ↦ t.1=t.2 ∨ F.Adj t.1 t.2)

def links (G : SimpleGraph V) (e : W ⊕ U ≃ V) (c : W → I) (t : U × U) (i : I) :=
  univ.filter (fun w ↦ c w = i ∧ G.Adj (returned e t.1) (baseMap e w) ∧
    G.Adj (returned e t.2) (baseMap e w))

def Linked (G : SimpleGraph V) (e : W ⊕ U ≃ V) (F : SimpleGraph U)
    (c : W → I) (J : U → Finset I) (η : ℝ) : Prop :=
  (∀ u v, F.Adj u v → J u = J v ∧ G.Adj (returned e u) (returned e v)) ∧
  ∀ t ∈ tests F, ∀ i ∉ J t.1, η * Fintype.card W ≤ ((links G e c t i).card:ℝ)

theorem simultaneous_caps (G : SimpleGraph V) (e : W ⊕ U ≃ V) (F : SimpleGraph U)
    (c : W → I) (J : U → Finset I) {v : I → ℝ} (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i = 1) {ε η ξ : ℝ} (hε : 0 < ε) (hξ : 0 < ξ)
    (hlink : Linked G e F c J η)
    (hbad : ∀ t ∈ tests F, Box.restrictedVolume (G.comap (baseMap e))
      (FewOutside (J t.1) (links G e c t) v ε
        (Fintype.card I * editRadius (G.comap (baseMap e)) c)) ≤
      ξ * gridVolume (G.comap (baseMap e))) :
    gridVolume G ≤ gridVolume (G.comap (baseMap e)) *
      ((Fintype.card (U × U):ℝ)*ξ + pairVolume F * ∏ u, reinsertionCap (J u) v ε) := by
  let B := G.comap (baseMap e)
  let Q := Fintype.card I * editRadius B c
  let P (t : U × U) := FewOutside (J t.1) (links G e c t) v ε Q
  let T := tests F
  let cap (u : U) := reinsertionCap (J u) v ε
  have hp (t : U × U) : Box.Down (P t) := fewOutside_down _ _ _ _ _
  have hd : Box.Down (fun f ↦ ∃ t ∈ T, P t f) := by
    rintro x y hxy ⟨t,ht,hy⟩
    exact ⟨t,ht,hp t hxy hy⟩
  have hr : Box.restrictedVolume B (fun f ↦ ∃ t ∈ T, P t f) ≤
      (Fintype.card (U × U):ℝ)*(ξ * gridVolume B) := by
    refine (rare_union B T P hp).trans ((sum_le_card_nsmul T _
      (ξ * gridVolume B) hbad).trans ?_)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
      (mul_nonneg hξ.le (gridVolume_nonneg _))
  have hc : ∀ u w, F.Adj u w → cap u = cap w :=
    fun u w h ↦ congrArg (fun A ↦ reinsertionCap A v ε) (hlink.1 u w h).1
  refine (scaled_projection G e F cap (fun u ↦ (reinsertionCap_pos _ hv hε).le) hc _
    hd ?_).trans ((add_le_add hr le_rfl).trans_eq ?_)
  · intro x hx hx'
    have hR (t : U × U) (ht : t ∈ T) :
        (∑ u ∈ ({returned e t.1,returned e t.2}:Finset V), x u) ≤ cap t.1 := by
      have hcl : G.IsClique (({returned e t.1,returned e t.2}:Finset V) : Set V) := by
        rcases (mem_filter.mp ht).2 with h|h
        · rw [h]; simp
        · simpa using (fun _ : returned e t.1 ≠ returned e t.2 ↦ (hlink.1 _ _ h).2)
      refine reinsert_bound G (baseMap e) c (J t.1) (links G e c t) _ hcl
        (fun _ _ _ hw ↦ (mem_filter.mp hw).2.1) ?_ x v ε hx hs Q le_rfl ?_
      · intro i _ w hw y hy
        obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hw
        rcases mem_insert.mp hy with rfl|hy
        · exact h₁
        · rwa [mem_singleton.mp hy]
      · intro i hi
        exact lt_of_not_ge (fun h ↦ hx' ⟨t,ht,i,hi,h⟩)
    constructor
    · intro u
      simpa using hR (u,u) (mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩)
    · intro u w hw
      have hne : returned e u ∉ ({returned e w} : Finset V) := by
        simpa using (returned e).injective.ne hw.ne
      simpa only [sum_insert hne,sum_singleton] using
        hR (u,w) (mem_filter.mpr ⟨mem_univ _,Or.inr hw⟩)
  · change _ + gridVolume B * (pairVolume F * ∏ u, cap u) = gridVolume B *
      ((Fintype.card (U × U):ℝ)*ξ + pairVolume F * ∏ u, cap u)
    ring

#print axioms simultaneous_caps
end
end KiwiLean.P6b.Fibers
