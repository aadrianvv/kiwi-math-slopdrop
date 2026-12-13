import KiwiLean.P6b.TwoPartMasks
import KiwiLean.P6b.InducedParts

/-! Sort the two independent classes and the exceptional chain in the
incomparability graph, preserving the original poset. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V X A : Type} [PartialOrder V]

theorem sorted_independent {Y : Type} [Fintype Y] (w : Y ↪ V)
    (h : ∀ a b, ¬ (compGraph V)ᶜ.Adj (w a) (w b)) {n : ℕ} (hn : Fintype.card Y = n) :
    ∃ t : Fin n ≃ Y, StrictMono (fun i ↦ w (t i)) := by
  let _ : LinearOrder Y := LinearOrder.lift' (fun y ↦ toLinearExtension (w y))
    (fun _ _ he ↦ w.injective he)
  let t := Fintype.orderIsoFinOfCardEq Y hn
  refine ⟨t.toEquiv,?_⟩
  intro i j hij
  have hne : w (t i) ≠ w (t j) := fun he ↦ hij.ne (t.injective (w.injective he))
  have hcmp : (compGraph V).Adj (w (t i)) (w (t j)) := by
    by_contra hb
    exact h _ _ (((compGraph V).compl_adj _ _).mpr ⟨hne,hb⟩)
  have he : toLinearExtension (w (t i)) < toLinearExtension (w (t j)) := t.strictMono hij
  exact (compGraph_adj.mp hcmp).resolve_right (fun hs ↦ he.not_ge (lin_lt hs).le)

variable [Fintype X] [Fintype A]

omit [Fintype A] in
theorem sorted_core (e : X ⊕ A ≃ V) (f : X → Bool)
    (hc : ∀ x y, f x = f y → ¬(compGraph V)ᶜ.Adj (baseMap e x) (baseMap e y)) :
    ∃ t : Core (colorPart f false).card (colorPart f true).card ≃ X,
      (∀ x, f (t x) = owner x) ∧
      StrictMono (fun i ↦ baseMap e (t (.inl i))) ∧
      StrictMono (fun i ↦ baseMap e (t (.inr i))) := by
  let L := {x : X // f x = false}
  let R := {x : X // ¬f x = false}
  let u : L ↪ V := ⟨fun x ↦ baseMap e x.val,
    fun _ _ he ↦ Subtype.ext ((baseMap e).injective he)⟩
  let w : R ↪ V := ⟨fun x ↦ baseMap e x.val,
    fun _ _ he ↦ Subtype.ext ((baseMap e).injective he)⟩
  have hL : Fintype.card L = (colorPart f false).card := by
    unfold L
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext x
    simp [colorPart]
  have hR : Fintype.card R = (colorPart f true).card := by
    unfold R
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext x
    simp [colorPart]
  have tr (x : R) : f x.val = true := Bool.eq_true_of_not_eq_false x.property
  obtain ⟨l,hl⟩ := sorted_independent u
    (fun x y ↦ hc _ _ (x.property.trans y.property.symm)) hL
  obtain ⟨r,hr⟩ := sorted_independent w
    (fun x y ↦ hc _ _ ((tr x).trans (tr y).symm)) hR
  refine ⟨(Equiv.sumCongr l r).trans (Equiv.sumCompl (fun x ↦ f x = false)),?_,hl,hr⟩
  rintro (a|b)
  · exact (l a).property
  · exact tr (r b)

def touched (e : X ⊕ A ≃ V) (a : A) :=
  univ.filter (fun x ↦ (compGraph V)ᶜ.Adj (returned e a) (baseMap e x))

theorem chain_model (e : X ⊕ A ≃ V) (f : X → Bool) {D E : ℕ}
    (hc : ∀ x y, f x = f y → ¬(compGraph V)ᶜ.Adj (baseMap e x) (baseMap e y))
    (ha : ∀ a b, ¬(compGraph V)ᶜ.Adj (returned e a) (returned e b))
    (hd : ∀ x, (crossMiss ((compGraph V)ᶜ.comap (baseMap e)) f x).card ≤ D)
    (he : ∀ a, (touched e a).card ≤ E) :
    ∃ F : Core (colorPart f false).card (colorPart f true).card ⊕ Fin (Fintype.card A) ≃ V,
      SparseChains F D ∧ StrictMono (returned F) ∧
        ∀ i, (univ.filter (fun x ↦ ¬baseMap F x < returned F i ∧
          ¬returned F i < baseMap F x)).card ≤ E := by
  obtain ⟨t,hcol,hl,hr⟩ := sorted_core e f hc
  obtain ⟨a,hs⟩ := sorted_independent (returned e) ha rfl
  let F := (Equiv.sumCongr t a).trans e
  have hmiss {x y : X} (hne : f x ≠ f y)
      (h : (compGraph V).Adj (baseMap e x) (baseMap e y)) :
      y ∈ crossMiss ((compGraph V)ᶜ.comap (baseMap e)) f x :=
    mem_crossMiss.mpr ⟨hne,fun h' ↦ (((compGraph V).compl_adj _ _).mp h').2 h⟩
  have hneq (l r) : f (t (.inl l)) ≠ f (t (.inr r)) := by
    rw [hcol,hcol]
    exact Bool.false_ne_true
  refine ⟨F,⟨hl,hr,?_,?_,?_,?_⟩,hs,?_⟩
  · intro r
    refine le_trans ?_ (hd (t (.inr r)))
    refine card_le_card_of_injOn (fun l ↦ t (.inl l)) ?_ (t.injective.comp Sum.inl_injective).injOn
    intro l h
    exact hmiss (hneq l r).symm (Or.inr (mem_filter.mp h).2)
  · intro l
    refine le_trans ?_ (hd (t (.inl l)))
    refine card_le_card_of_injOn (fun r ↦ t (.inr r)) ?_ (t.injective.comp Sum.inr_injective).injOn
    intro r h
    exact hmiss (hneq l r) (Or.inl (mem_filter.mp h).2)
  · intro l
    refine le_trans ?_ (hd (t (.inl l)))
    refine card_le_card_of_injOn (fun r ↦ t (.inr r)) ?_ (t.injective.comp Sum.inr_injective).injOn
    intro r h
    exact hmiss (hneq l r) (Or.inr (mem_filter.mp h).2)
  · intro r
    refine le_trans ?_ (hd (t (.inr r)))
    refine card_le_card_of_injOn (fun l ↦ t (.inl l)) ?_ (t.injective.comp Sum.inl_injective).injOn
    intro l h
    exact hmiss (hneq l r).symm (Or.inl (mem_filter.mp h).2)
  · intro i
    refine le_trans ?_ (he (a i))
    refine card_le_card_of_injOn t ?_ t.injective.injOn
    intro x h
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,((compGraph V).compl_adj _ _).mpr
      ⟨fun h ↦ Sum.inr_ne_inl (e.injective h),fun h ↦ h.elim h₂ h₁⟩⟩

#print axioms sorted_core
#print axioms chain_model
end
end KiwiLean.P6b.TwoPart
