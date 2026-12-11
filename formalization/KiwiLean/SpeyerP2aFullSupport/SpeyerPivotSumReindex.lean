module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotLocalActual
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotWeightFactor

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical

theorem sum_filter_equiv {α β K : Type*} [Fintype α] [Fintype β] [AddCommMonoid K]
    (Q : α → Prop) [DecidablePred Q] (e : {x // Q x} ≃ β) (f : α → K) (g : β → K)
    (H : ∀ x : {x // Q x}, f x.val = g (e x)) :
    (∑ x, if Q x then f x else 0) = ∑ y, g y := by
  rw [←Finset.sum_filter, ←Finset.sum_subtype_eq_sum_filter]
  exact Equiv.sum_comp e g ▸ Finset.sum_congr (by ext; simp) (fun x _ => H x)

noncomputable def chart_base_equiv {α β : Type*} (D : Matroid β)
    (j : α → β) (hj : Function.Injective j) (hD : D.E = range j) :
    BasesOn (D.comap j) ≃ BasesOn D := by
  have E {B : Set α} : (D.comap j).IsBase B ↔ D.IsBase (j '' B) := by
    have H : j '' (j ⁻¹' D.E) = D.E := image_preimage_eq_of_subset hD.le
    have I : j ⁻¹' D.E=univ := hD ▸ eq_univ_of_forall (fun i => ⟨i,rfl⟩)
    rw [comap_isBase_iff,H,isBasis_ground_iff,I]
    simp [hj.injOn]
  let g (B : BasesOn (D.comap j)) : BasesOn D := ⟨j '' B.val,E.mp B.property⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro B C h
    exact Subtype.ext (hj.image_injective (congrArg Subtype.val h))
  · intro F
    have J : j '' (j ⁻¹' F.val) = F.val := image_preimage_eq_of_subset (F.property.subset_ground.trans hD.le)
    exact ⟨⟨j ⁻¹' F.val,E.mpr (J.symm ▸ F.property)⟩,Subtype.ext J⟩

theorem chart_base_equiv_symm_val {α β : Type*} (D : Matroid β)
    (j : α → β) (hj : Function.Injective j) (hD : D.E = range j) (B : BasesOn D) :
    ((chart_base_equiv D j hj hD).symm B).val = j ⁻¹' B.val := by
  have H := congrArg Subtype.val ((chart_base_equiv D j hj hD).apply_symm_apply B)
  change j '' ((chart_base_equiv D j hj hD).symm B).val = B.val at H
  rw [← H, hj.preimage_image]

#print axioms chart_base_equiv_symm_val
#print axioms sum_filter_equiv
end KiwiLean.Speyer.Structure
