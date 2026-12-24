import KiwiLean.P6b.BoxMesh
import KiwiLean.P6b.TwoPartEdgeCost

/-! Simultaneous fibers above an arbitrary induced base. A single down-closed
exceptional event is paid for only once; the remaining fibers are estimated
by the actual selected-edge mesh, not by independent endpoint boxes. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

variable {V W A I : Type}

def baseMap (e : W ⊕ A ≃ V) : W ↪ V :=
  ⟨fun w ↦ e (.inl w),fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩

def returned (e : W ⊕ A ≃ V) : A ↪ V :=
  ⟨fun i ↦ e (.inr i),fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem mesh_comap (G : SimpleGraph V) (e : W ↪ V) {K : ℕ} {x : V → ℕ}
    (hx : x ∈ grid G K) : x ∘ e ∈ grid (G.comap e) K := by
  apply mem_grid.mpr
  intro S hS
  have H : G.IsClique ((S.map e : Finset V) : Set V) := by
    intro a ha b hb hab
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp (show a ∈ S.map e from ha)
    obtain ⟨b',hb',rfl⟩ := Finset.mem_map.mp (show b ∈ S.map e from hb)
    exact hS ha' hb' (fun h ↦ hab (congrArg e h))
  simpa only [Finset.sum_map,Function.comp_apply] using mem_grid.mp hx _ H

theorem mesh_adj {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) {K : ℕ}
    {x : V → ℕ} (hx : x ∈ grid G K) : x u + x v ≤ K := by
  have hc : G.IsClique (({u,v} : Finset V) : Set V) := by
    simpa using (fun _ : u ≠ v ↦ huv)
  have hu : u ∉ ({v} : Finset V) := by simpa using huv.ne
  simpa only [sum_insert hu,sum_singleton] using mem_grid.mp hx {u,v} hc

variable [Fintype A] [DecidableEq A]

def returning (G : SimpleGraph V) (e : W ⊕ A ≃ V) (P : (W → ℝ) → Prop) (K : ℕ) :
    Finset (A → ℕ) :=
  ((grid G K).filter (fun x ↦ ¬P (fun w ↦ (x (baseMap e w):ℝ)/K))).image
    (fun x ↦ x ∘ returned e)

private theorem projected_card (G : SimpleGraph V) (e : W ⊕ A ≃ V)
    (P : (W → ℝ) → Prop) (K : ℕ) :
    (grid G K).card ≤ (Box.restrictedGrid (G.comap (baseMap e)) P K).card *
      (K+1)^Fintype.card A +
      (grid (G.comap (baseMap e)) K).card * (returning G e P K).card := by
  let B := G.comap (baseMap e)
  let cube := Fintype.piFinset (fun _ : A ↦ range (K+1))
  let bad := Box.restrictedGrid B P K ×ˢ cube
  let good := grid B K ×ˢ returning G e P K
  have h : (grid G K).card ≤ (bad ∪ good).card := by
    apply card_le_card_of_injOn (fun x : V → ℕ ↦ (x ∘ baseMap e,x ∘ returned e))
    · intro x hx
      have hb := mesh_comap G (baseMap e) hx
      by_cases hp : P (fun w ↦ (x (baseMap e w):ℝ)/K)
      · refine mem_union_left _ (mem_product.mpr ⟨(Box.mem_restricted _ _).mpr ⟨hb,hp⟩,
          Fintype.mem_piFinset.mpr ?_⟩)
        intro i
        refine mem_range.mpr (Nat.lt_succ_of_le ?_)
        simpa only [Function.comp_apply,sum_singleton] using
          mem_grid.mp hx {returned e i} (by simp)
      · exact mem_union_right _ (mem_product.mpr
          ⟨hb,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp⟩,rfl⟩⟩)
    · intro x _ y _ hxy
      funext v
      obtain ⟨w|i,rfl⟩ := e.surjective v
      · exact congrFun (Prod.mk.inj hxy).1 w
      · exact congrFun (Prod.mk.inj hxy).2 i
  have hc : cube.card = (K+1)^Fintype.card A := by simp [cube,Fintype.card_piFinset]
  exact h.trans (by simpa only [bad,good,card_product,hc] using card_union_le bad good)

/-- The general simultaneous-fiber rule takes an explicit asymptotic
upper envelope for the good labels. -/
theorem projected_volume (G : SimpleGraph V) (e : W ⊕ A ≃ V)
    (P : (W → ℝ) → Prop) (hP : Box.Down P) {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (h : ∀ᶠ K : ℕ in atTop, ((returning G e P K).card:ℝ)/(K:ℝ)^Fintype.card A ≤ f K) :
    gridVolume G ≤ Box.restrictedVolume (G.comap (baseMap e)) P +
      gridVolume (G.comap (baseMap e)) * a := by
  let B := G.comap (baseMap e)
  have hcard : Fintype.card V = Fintype.card W + Fintype.card A :=
    (Fintype.card_congr e).symm.trans Fintype.card_sum
  have ht : Tendsto (fun K : ℕ ↦ (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun K : ℕ ↦ 1+1/(K:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (ht.const_div_atTop (1:ℝ)).const_add 1
  have hbad := (Box.restricted_limit B P hP).mul (h₁.pow (Fintype.card A))
  rw [one_pow,mul_one] at hbad
  apply le_of_tendsto_of_tendsto (gridVolume_limit G) (hbad.add ((gridVolume_limit B).mul hf))
  filter_upwards [h,eventually_gt_atTop 0] with K hK hk
  have hkn : (0:ℝ) < K := Nat.cast_pos.mpr hk
  have he : (K:ℝ)^Fintype.card V = (K:ℝ)^Fintype.card W * (K:ℝ)^Fintype.card A := by
    rw [hcard,pow_add]
  have H := (Nat.cast_le (α := ℝ)).mpr (projected_card G e P K)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at H
  refine (div_le_div_of_nonneg_right H (pow_nonneg hkn.le (Fintype.card V))).trans ?_
  rw [he,add_div,← div_mul_div_comm,← div_mul_div_comm,← div_pow,add_div,div_self hkn.ne']
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hK (by positivity))

variable [Fintype I] [DecidableEq I]

theorem mixed_fiber (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V)
    (F : SimpleGraph (A ⊕ I)) [DecidableRel F.Adj]
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {h : ℕ} (hh : h ≤ F.edgeFinset.card)
    (hA : ∀ u v, ¬ F.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ F.Adj (.inr i) (.inr j))
    (hedge : ∀ u i, F.Adj (.inl u) (.inr i) →
      G.Adj (returned e (.inl u)) (returned e (.inr i)))
    (c : (A ⊕ I) → ℝ) (cu : ∀ u, c (.inl u) = 1) (ci : ∀ i, b ≤ c (.inr i))
    (P : (W → ℝ) → Prop) (hP : Box.Down P)
    (hcap : ∀ x : V → ℝ, Feasible G x → (∀ v, 0 ≤ x v) →
      ¬P (x ∘ baseMap e) → ∀ v, x (returned e v) ≤ c v) :
    gridVolume G ≤ Box.restrictedVolume (G.comap (baseMap e)) P +
      gridVolume (G.comap (baseMap e)) * (U b h * ∏ v, c v) := by
  have ht : Tendsto (fun K : ℕ ↦ (K:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun K : ℕ ↦ 1+2/(K:ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (ht.const_div_atTop (2:ℝ)).const_add 1
  have h₂ : Tendsto (fun K : ℕ ↦ ∏ v, (c v+1/K)) atTop (𝓝 (∏ v, c v)) := by
    refine tendsto_finsetProd univ fun v _ ↦ ?_
    simpa only [add_zero] using (ht.const_div_atTop (1:ℝ)).const_add (c v)
  have H := ((h₁.pow (Fintype.card (A ⊕ I))).const_mul (U b h)).mul h₂
  rw [one_pow,mul_one] at H
  apply projected_volume G e P hP H
  filter_upwards [eventually_gt_atTop 0] with K hK
  apply selected_edge_cost F hb hb' hh hA hI c cu ci hK
  · intro z hz v
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hbad⟩ := mem_filter.mp hx
    have hf : Feasible G (fun u ↦ (x u:ℝ)/K) := by
      intro S hS
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast mem_grid.mp hx S hS
    exact (div_le_iff₀ (show (0:ℝ) < K by positivity)).mp
      (hcap _ hf (fun _ ↦ by positivity) hbad v)
  · intro z hz u i hui
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mesh_adj (hedge u i hui) (mem_filter.mp hx).1

#print axioms projected_volume
#print axioms mixed_fiber
end
end KiwiLean.P6b.TwoPart
