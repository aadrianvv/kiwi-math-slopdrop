import KiwiLean.WordTrees.Wave53_1Chains
import Mathlib.Data.Fintype.CardEmbedding

namespace KiwiLean.Wave53_1
variable {A Q X : Type*}

def Free (i : A ↪ Q) : Set Q := (Set.range i)ᶜ

noncomputable def anchorComplement (i : A ↪ Q) : A ⊕ Free i ≃ Q := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective i i.injective) (Equiv.refl (Free i))).trans
    (Equiv.Set.sumCompl (Set.range i))

@[simp] theorem anchorComplement_inl (i : A ↪ Q) (a : A) :
    anchorComplement i (.inl a)=i a := by
  classical
  change Equiv.Set.sumCompl (Set.range i) (.inl ((Equiv.ofInjective i i.injective) a))=i a
  rw [Equiv.Set.sumCompl_apply_inl]
  rfl

@[simp] theorem anchorComplement_inr (i : A ↪ Q) (a : Free i) :
    anchorComplement i (.inr a)=a.val := by
  classical
  change Equiv.Set.sumCompl (Set.range i) (.inr a)=a.val
  exact Equiv.Set.sumCompl_apply_inr _ _

noncomputable def extendEmbedding (i : A ↪ Q) (j : A ↪ X) :
    {e : Q ↪ X // ∀ a,e (i a)=j a} ≃ (Free i ↪ Free j) where
  toFun f :=
    ⟨fun q => ⟨f.val q.val,by
      rintro ⟨a,e⟩
      apply q.property
      exact ⟨a,f.val.injective ((f.property a).trans e)⟩⟩,
      fun q q' h => Subtype.ext (f.val.injective (congrArg Subtype.val h))⟩
  invFun g :=
    ⟨(anchorComplement i).symm.toEmbedding.trans
      ((Function.Embedding.sumMap (Function.Embedding.refl A) g).trans (anchorComplement j).toEmbedding),
      by
        intro a
        change anchorComplement j
          (Sum.map id g ((anchorComplement i).symm (i a)))=j a
        rw [show (anchorComplement i).symm (i a)=Sum.inl a from
          (Equiv.symm_apply_eq _).mpr (anchorComplement_inl _ _).symm]
        simp⟩
  left_inv := by
    intro f
    apply Subtype.ext
    ext q
    obtain ⟨u,rfl⟩ := (anchorComplement i).surjective q
    cases u with
    | inl a =>
      change anchorComplement j (Sum.map id _ ((anchorComplement i).symm (anchorComplement i (.inl a))))=
        f.val (anchorComplement i (.inl a))
      rw [Equiv.symm_apply_apply,anchorComplement_inl]
      exact (anchorComplement_inl _ _).trans (f.property a).symm
    | inr a =>
      change anchorComplement j (Sum.map id _ ((anchorComplement i).symm (anchorComplement i (.inr a))))=
        f.val (anchorComplement i (.inr a))
      rw [Equiv.symm_apply_apply]
      exact (anchorComplement_inr _ _).trans (congrArg f.val (anchorComplement_inr _ _).symm)
  right_inv := by
    intro g
    ext q
    change anchorComplement j (Sum.map id g ((anchorComplement i).symm q.val))=(g q).val
    rw [show (anchorComplement i).symm q.val=Sum.inr q from
      (Equiv.symm_apply_eq _).mpr (anchorComplement_inr _ _).symm]
    simp

theorem extendEmbedding_card [Fintype A] [Fintype Q] [Fintype X] (i : A ↪ Q) (j : A ↪ X) :
    letI := Fintype.ofFinite {e : Q ↪ X // ∀ a,e (i a)=j a}
    Fintype.card {e : Q ↪ X // ∀ a,e (i a)=j a} =
      (Fintype.card X-Fintype.card A).descFactorial (Fintype.card Q-Fintype.card A) := by
  classical
  let _ : Fintype {e : Q ↪ X // ∀ a,e (i a)=j a} := Fintype.ofFinite _
  let _ : Fintype (Free i) := Fintype.ofFinite _
  let _ : Fintype (Free j) := Fintype.ofFinite _
  let _ : Fintype (Free i ↪ Free j) := Fintype.ofFinite _
  have h₁ := Fintype.card_congr (anchorComplement i)
  have h₂ := Fintype.card_congr (anchorComplement j)
  rw [Fintype.card_sum] at h₁ h₂
  rw [Fintype.card_congr (extendEmbedding i j),Fintype.card_embedding_eq,
    show Fintype.card (Free i)=Fintype.card Q-Fintype.card A by omega,
    show Fintype.card (Free j)=Fintype.card X-Fintype.card A by omega]

#print axioms extendEmbedding_card
end KiwiLean.Wave53_1
