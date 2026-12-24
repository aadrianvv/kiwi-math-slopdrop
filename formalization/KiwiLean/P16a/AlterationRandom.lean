module

public import KiwiLean.P16a.AlterationRandomSample
public import KiwiLean.P16a.Pool

/-! Delete one edge for every overloaded witness. Multiple witnesses may
charge the same edge, so the number of deletions is at most the charge. -/
@[expose] public section
namespace KiwiLean.P16a.Critical
open Finset
open scoped Nat.Prime
noncomputable section

variable {P : Finset ℕ} {X : Finset (Finset ℕ)} {n t r L : ℕ} {Z : ℝ}

namespace Alteration

private def pick (W : Finset (Finset ℕ)) : Finset ℕ :=
  if h : W.Nonempty then h.choose else ∅

private lemma pick_mem {W : Finset (Finset ℕ)} (h : W.Nonempty) : pick W ∈ W := by
  rw [pick,dite_eq_left h]
  exact h.choose_spec

/-- After removing all marked edges there cannot be any witness left,
as the chosen edge of that witness would have been marked. -/
theorem prune (P : Finset ℕ) (r L : ℕ) (T : Finset (Finset ℕ)) :
    ∃ U ⊆ T, T.card ≤ U.card + charge P r L T ∧
      ∀ S ⊆ P, S.card ≤ L → (U ∩ S.powersetCard r).card ≤ S.card := by
  let marks (s : ℕ) (S : Finset ℕ) :=
    ((T ∩ S.powersetCard r).powersetCard (s+1)).image pick
  let B (s : ℕ) := (P.powersetCard s).biUnion (marks s)
  let D := (range (L+1)).biUnion B
  have hd : D.card ≤ charge P r L T := by
    refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun S _ => ?_)
    exact card_image_le.trans_eq (card_powersetCard _ _)
  refine ⟨T \ D,sdiff_subset,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hd _),?_⟩
  intro S hs hl
  by_contra! h
  obtain ⟨W,hw,hc⟩ := exists_subset_card_eq (show S.card+1 ≤ _ from h)
  have he : pick W ∈ W := pick_mem (card_pos.mp (by omega))
  have hm : pick W ∈ marks S.card S := mem_image_of_mem pick
    (mem_powersetCard.mpr ⟨hw.trans (inter_subset_inter sdiff_subset Subset.rfl),hc⟩)
  have hD : pick W ∈ D := mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hs,rfl⟩,hm⟩⟩
  exact (mem_sdiff.mp (mem_inter.mp (hw he)).1).2 hD

end Alteration

/-- The expected charge may grow with the sample size. A sample of size
`4*t` leaves enough distinct products to retain exactly `P.card + t` of them. -/
theorem alteration_lower (hP : P ⊆ Nat.primesLE n) (hX : X ⊆ P.powersetCard r)
    (hprod : ∀ A ∈ X, (∏ p ∈ A, p) ≤ n) (ht : 0 < t)
    (hp : P.card ≤ t) (hx : 4*t ≤ X.card) (hz : 1 ≤ Z)
    (hb : ((P.card:ℝ)+1)*(4*t)*2^L ≤ (X.card:ℝ)*Z)
    (hcost : ((L:ℝ)+1)*Z^(L+1) < t) :
    L + 1 ≤ f (π n+t) n := by
  obtain ⟨T,hT,hc⟩ := Alteration.sample (P := P) r (by omega : 0 < 4*t)
    hx hz (by push_cast; exact hb) hcost
  obtain ⟨htx,htc⟩ := mem_powersetCard.mp hT
  obtain ⟨U,hu,huc,hs⟩ := Alteration.prune P r L T
  obtain ⟨V,hv,hvc⟩ := exists_subset_card_eq (show P.card+t ≤ U.card by omega)
  let e := (equivFinOfCardEq hvc).symm
  let A (i : Fin (P.card+t)) := (e i).val
  have hi : Function.Injective A := fun _ _ he => e.injective (Subtype.ext he)
  have he (i : Fin (P.card+t)) := mem_powersetCard.mp (hX (htx (hu (hv (e i).property))))
  refine f_lower_products hP A (fun i => (he i).1) hi
    (fun i => hprod _ (htx (hu (hv (e i).property)))) ?_ rfl ht
  intro S hS hl
  refine le_trans (card_le_card_of_injOn A ?_ hi.injOn) (hs S hS hl)
  intro i h
  exact mem_inter.mpr ⟨hv (e i).property,mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(he i).2⟩⟩

end
end KiwiLean.P16a.Critical
