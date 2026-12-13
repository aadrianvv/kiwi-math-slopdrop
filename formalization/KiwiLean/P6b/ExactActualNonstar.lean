import KiwiLean.P6b.ExactTouched
import KiwiLean.P6b.ExactWordNonstarMass

/-! Probability budget for an actual legal word with two disjoint
inversions. The witness indexes slots, not the subsequently permuted
identities, so it can be fixed uniformly over all legal assignments. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {V : Type} [Fintype V] [PartialOrder V] {k r : ℕ} {m : Fin k → ℕ}
    {e : Blocks m ≃ V} {w : Interleaving m (Fintype.card V)}

theorem actual_nonstar_mass (hs : ∀ x y, e x < e y → x.1 < y.1)
    (f : Fin 4 ⊕ Fin r ≃ ↥(touchedBlocks w))
    (h01 : (f (.inl 0)).val.1 < (f (.inl 1)).val.1 ∧
      sorted w.property (f (.inl 1)).val < sorted w.property (f (.inl 0)).val)
    (h23 : (f (.inl 2)).val.1 < (f (.inl 3)).val.1 ∧
      sorted w.property (f (.inl 3)).val < sorted w.property (f (.inl 2)).val)
    {b : ℝ} (hb : 0 < b)
    (hm : ∀ i, b ≤ (m i - (touchedPart w i).card + 1 : ℕ)) :
    ((assignments e w).card:ℝ)/(∏ i, (m i).factorial : ℕ) ≤
      ((orderedPairs (omissions e)).card:ℝ)*(2*((omissions e).card:ℝ))^r*(b⁻¹)^(r+4) := by
  classical
  let L := ↥(assignments e w)
  let F : L → labels (w := r) (omissions e) := fun σ ↦ by
    let g (j : Fin 4 ⊕ Fin r) := assign σ.val (f j).val
    have hg : Function.Injective g := fun i j h ↦
      f.injective (Subtype.ext ((assign σ.val).injective h))
    have hσ := mem_assignments.mp σ.property
    have H := (compatible_iff hs).mp hσ
    refine ⟨g,?_,fun j ↦ touched_endpoint hs hσ (f (.inr j)).val (f (.inr j)).property⟩
    change ((g (.inl 0),g (.inl 1)),(g (.inl 2),g (.inl 3))) ∈ orderedPairs (omissions e)
    rw [mem_orderedPairs]
    unfold EdgeDisjoint
    refine ⟨⟨H _ _ h01.1 h01.2,H _ _ h23.1 h23.2⟩,?_,?_,?_,?_⟩ <;>
      exact hg.ne (fun h ↦ by have hh := Sum.inl.inj h; omega)
  have hc : ∑ i, (touchedPart w i).card = r+4 := by
    have hh := Fintype.card_congr f
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
      touchedBlocks_card] at hh
    rw [touchedPart_sum,← hh,Nat.add_comm]
  let σ : L ↪ (∀ i, Equiv.Perm (Fin (m i))) := ⟨Subtype.val,Subtype.val_injective⟩
  have H := nonstar_one_word (omissions e) F σ (touchedPart w) hb hm hc ?_
  · simpa only [L,Nat.card_eq_fintype_card,Fintype.card_coe] using H
  · intro u v huv i j hj
    let x : ↥(touchedBlocks w) := ⟨⟨i,j⟩,(mem_touchedPart w i j).mp hj⟩
    obtain ⟨q,hq⟩ := f.surjective x
    have he := congrFun (congrArg Subtype.val huv) q
    change assign u.val (f q).val = assign v.val (f q).val at he
    rw [hq] at he
    exact eq_of_heq (Sigma.mk.inj he).2

#print axioms actual_nonstar_mass

end
end KiwiLean.P6b.Exact
