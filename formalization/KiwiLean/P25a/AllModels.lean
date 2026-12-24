import KiwiLean.P25a.NIPTransfer

/-! R407. Transfer the color bound to every unary expansion of every
model. Restrict a putative shattering formula to a countable elementary
substructure in the expanded language. Its reduct is isomorphic to the
original model, so the colored action argument applies. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
open scoped FirstOrder Cardinal
set_option autoImplicit false

universe u
variable {α M : Type u} {L : Language}
    [L.Structure α] {k : ℕ}

private theorem countable_colors [Countable L.Symbols] (m : ℕ) :
    Countable (L.sum (predicates m)).Symbols := by
  apply Cardinal.mk_le_aleph0_iff.mp
  change (L.sum (predicates m)).card ≤ ℵ₀
  simp only [Language.card_sum,add_le_aleph0,lift_le_aleph0]
  have small : Countable (predicates m).Symbols := by
    change Countable ((Σ _ : ℕ, Empty) ⊕ Σ n : ℕ, Fin m × PLift (n = 1))
    infer_instance
  exact ⟨mk_le_aleph0_iff.mpr inferInstance,mk_le_aleph0_iff.mpr small⟩

private theorem color_reduct (m : ℕ) [(L.sum (predicates m)).Structure α]
    (op : ∀ {n} (F : L.Functions n) (x : Fin n → α),
      funMap (L := L.sum (predicates m)) (Sum.inl F) x = funMap F x)
    (rel : ∀ {n} (R : L.Relations n) (x : Fin n → α),
      RelMap (L := L.sum (predicates m)) (Sum.inl R) x ↔ RelMap R x) :
    ColoredAction (automorphisms L α) (L.sum (predicates m)) := by
  constructor
  · rintro _ ⟨g,rfl⟩ n (F|F) x
    · change funMap (L := L.sum (predicates m)) (Sum.inl F) (g ∘ x) =
        g (funMap (L := L.sum (predicates m)) (Sum.inl F) x)
      rw [op,op,g.map_fun]
    · cases F
  · rintro n (R|R)
    · right
      rintro _ ⟨g,rfl⟩ x
      exact (rel R (g ∘ x)).trans ((g.map_rel' R x).trans (rel R x).symm)
    · exact .inl R.2.down

variable [Infinite α] [Countable α] [DecidableEq α]
    (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
    (split : Splits (automorphisms L α) k)
include oligo split

private theorem countable_colored (m : ℕ) [(L.sum (predicates m)).Structure M]
    [Countable M] [Nonempty M]
    (model : let _ := (LHom.sumInl : L →ᴸ L.sum (predicates m)).reduct M
             M ⊨ L.completeTheory α) : NIP (L.sum (predicates m)) M := by
  let L' := L.sum (predicates m)
  let _ := (LHom.sumInl : L →ᴸ L').reduct M
  have _ : M ⊨ L.completeTheory α := model
  obtain ⟨e⟩ := Agree.countable_iso (M := M) (N := α) oligo
  let _ : L'.Structure α := e.toEquiv.inducedStructure
  have act : ColoredAction (automorphisms L α) L' := by
    apply color_reduct
    · intro n F x
      change e (funMap F (e.symm ∘ x)) = funMap F x
      rw [e.map_fun]
      congr 1
      ext i
      exact e.toEquiv.apply_symm_apply _
    · intro n R x
      change RelMap R (e.symm ∘ x) ↔ RelMap R x
      exact e.symm.map_rel' R x
  intro σ τ _ _ ψ
  exact NIP.of_equiv (L := L') e.toEquiv.inducedStructureEquiv
    (act.nip (oligo_univ oligo) (automorphisms_closed L α) split) ψ

theorem Splits.monadic [Countable L.Symbols] : MonadicallyNIP L α := by
  intro M _ _ m P
  let _ := interpret P
  let L' := L.sum (predicates m)
  have _ : Countable L'.Symbols := countable_colors _
  have em : α ≅[L] M := elementarilyEquivalent_iff.mpr (fun ψ =>
    (realize_iff_of_model_completeTheory α M ψ).symm)
  have _ : Infinite M := em.infinite
  apply NIP.of_countable
  intro S count
  apply countable_colored oligo split m
  let j : L →ᴸ L' := LHom.sumInl
  let _ : L.Structure S := j.reduct S
  apply Theory.model_iff_subset_completeTheory.mpr
  intro ψ hψ
  exact (j.realize_onSentence S ψ).mp ((S.realize_sentence (j.onSentence ψ)).mpr
    ((j.realize_onSentence M ψ).mpr ((realize_iff_of_model_completeTheory α M ψ).mpr hψ)))

#print axioms Splits.monadic
end KiwiLean.P25a
