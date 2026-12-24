import KiwiLean.P6b.ExactFanSupport

/-! The labeled images of a fixed fan are equiprobable. Count
unordered leaf sets, so no artificial ordering of leaves is needed. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ} {a b : Fin k}

theorem within_card (m : Fin k → ℕ) :
    Fintype.card (Within m) = ∏ i, (m i).factorial := by
  unfold Within
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ ↦ by rw [Fintype.card_perm,Fintype.card_fin]

private theorem send_leaves {r : ℕ} {S T : Finset (Fin r)} (h : S.card = T.card) :
    ∃ π : Equiv.Perm (Fin r), S.image π = T := by
  let e := Finset.equivOfCardEq h
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun x : S ↦ x.val) (fun x : S ↦ (e x).val)
    Subtype.val_injective (fun _ _ he ↦ e.injective (Subtype.ext he))
  refine ⟨π,eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have hh : π i = (e ⟨i,hi⟩).val := hπ ⟨i,hi⟩
    rw [hh]
    exact (e ⟨i,hi⟩).property
  · rw [card_image_of_injective _ π.injective,h]

private theorem send_fan (hab : a ≠ b) (p p' : Fin (m a)) {S T : Finset (Fin (m b))}
    (h : S.card = T.card) :
    ∃ ρ : Within m, ρ a p = p' ∧ S.image (ρ b) = T := by
  obtain ⟨π,hπ⟩ := send_leaves h
  let ρ : Within m := Function.update (Function.update (1 : Within m) b π) a (Equiv.swap p p')
  exact ⟨ρ,by simp [ρ],by simp [ρ,hab.symm,hπ]⟩

private def pickFan (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a))
    (T : Finset (Fin (m b))) (σ : Within m) := (σ a p,T.image (σ b))

private theorem pickFan_mono (hab : a ≠ b) (p : Fin (m a)) (T : Finset (Fin (m b)))
    (x y : Fin (m a) × Finset (Fin (m b))) (h : x.2.card = y.2.card) :
    (univ.filter fun σ ↦ pickFan m a b p T σ = x).card ≤
      (univ.filter fun σ ↦ pickFan m a b p T σ = y).card := by
  obtain ⟨ρ,hp,hT⟩ := send_fan hab x.1 y.1 h
  apply card_le_card_of_injOn (fun σ : Within m ↦ ρ*σ) _ (mul_right_injective ρ).injOn
  intro σ hσ
  have he := (mem_filter.mp hσ).2
  have h₁ : σ a p = x.1 := congrArg Prod.fst he
  have h₂ : T.image (σ b) = x.2 := congrArg Prod.snd he
  refine mem_filter.mpr ⟨mem_univ _,Prod.ext ?_ ?_⟩
  · exact (congrArg (ρ a) h₁).trans hp
  · rw [← h₂,image_image] at hT
    exact hT

theorem pickFan_card (hab : a ≠ b) (p p' : Fin (m a)) (T U : Finset (Fin (m b)))
    (h : T.card = U.card) :
    (m a * (m b).choose T.card) *
      (univ.filter fun σ : Within m ↦ (σ a p,T.image (σ b)) = (p',U)).card =
        ∏ i, (m i).factorial := by
  let R := (univ : Finset (Fin (m a))) ×ˢ (univ : Finset (Fin (m b))).powersetCard T.card
  let f := pickFan m a b p T
  have hr : R.card = m a * (m b).choose T.card := by
    simp only [R,card_product,card_powersetCard,card_univ,Fintype.card_fin]
  have hf : (↑(univ : Finset (Within m)) : Set (Within m)).MapsTo f R := by
    intro σ _
    exact mem_product.mpr ⟨mem_univ _,mem_powersetCard.mpr
      ⟨subset_univ _,card_image_of_injective _ (σ b).injective⟩⟩
  rw [← hr,← within_card,← card_univ,card_eq_sum_card_fiberwise hf]
  have hn (B : ℕ) : R.card * B = ∑ _ ∈ R, B := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  rw [hn]
  refine sum_congr rfl fun y hy ↦ ?_
  have he : U.card = y.2.card := h.symm.trans (mem_powersetCard.mp (mem_product.mp hy).2).2.symm
  exact le_antisymm (pickFan_mono hab p T (p',U) y he) (pickFan_mono hab p T y (p',U) he.symm)

private theorem mem_identity {w : Interleaving m n} {x y : Blocks m} :
    (x,y) ∈ wordSupport w 1 ↔ x.1 < y.1 ∧ sorted w.property y < sorted w.property x := by
  rw [mem_wordSupport]
  rfl

theorem fan_image (w : Interleaving m n) (p : Fin (m a)) (T : Finset (Fin (m b)))
    (hw : wordSupport w 1 = fan m a b p T) (σ : Within m) :
    wordSupport w σ = fan m a b (σ a p) (T.image (σ b)) := by
  let g (z : Blocks m × Blocks m) := (assign σ z.1,assign σ z.2)
  have he : wordSupport w σ = (wordSupport w 1).image g := by
    ext ⟨x,y⟩
    obtain ⟨x,rfl⟩ := (assign σ).surjective x
    obtain ⟨y,rfl⟩ := (assign σ).surjective y
    constructor
    · intro h
      exact mem_image.mpr ⟨(x,y),(mem_identity (w := w) (x := x) (y := y)).mpr (mem_wordSupport_at.mp h),rfl⟩
    · intro h
      obtain ⟨⟨u,v⟩,h,hg⟩ := mem_image.mp h
      have h₁ : u = x := (assign σ).injective (Prod.mk.inj hg).1
      have h₂ : v = y := (assign σ).injective (Prod.mk.inj hg).2
      subst u v
      exact (mem_wordSupport_at (w := w) (σ := σ) (x := x) (y := y)).mpr (mem_identity.mp h)
  rw [he,hw,fan,fan,image_image,image_image]
  refine image_congr fun j _ ↦ ?_
  simp only [Function.comp_apply,link,g]
  split <;> rfl

theorem fan_eq_iff {p p' : Fin (m a)} {T U : Finset (Fin (m b))} (h : T.Nonempty) :
    fan m a b p T = fan m a b p' U ↔ (p,T) = (p',U) := by
  constructor
  · intro he
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,_,hj⟩ := mem_fan.mp (he ▸ (link_mem_fan (p := p)).mpr hi :
      link m a b p i ∈ fan m a b p' U)
    have hp : p' = p := by
      by_cases hab : a < b
      · simp only [link,ite_eq_left hab] at hj
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hj).1).2
      · simp only [link,ite_eq_right hab] at hj
        exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj hj).2).2
    subst p'
    exact Prod.ext rfl (image_injective (link_injective m a b p) he)
  · intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl

#print axioms pickFan_card
#print axioms fan_image
end
end KiwiLean.P6b.Exact
