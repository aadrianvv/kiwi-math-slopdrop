module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFiberDen
public import KiwiLean.SpeyerP2aFullSupport.SpeyerGroundChart

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def blockMatroid (M : Matroid (Fin (n+1))) (x : RealZeroSum n) (k : ℝ) :
    Matroid (Fin (n+1)) :=
  (M ／ {i | k < x.val i}) ↾ {i | x.val i=k}

noncomputable def blockEnumeration (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (k : levelsOf s x) : Fin (fiberSpan s x k+1) → Fin (n+1) :=
  fun i => t (fiberOffsetEquiv s x hs k i).val

theorem blockEnumeration_injective (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (k : levelsOf s x) :
    Function.Injective (blockEnumeration s t x hs k) :=
  t.injective.comp (Subtype.val_injective.comp (fiberOffsetEquiv s x hs k).injective)

theorem blockEnumeration_range (M : Matroid (Fin (n+1))) (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x) :
    range (blockEnumeration s t x hs k) = (blockMatroid M x k.val).E := by
  ext j
  change (∃ i, t (fiberOffsetEquiv s x hs k i).val=j) ↔ x.val j=k.val
  constructor
  · rintro ⟨i,rfl⟩
    rw [refining_values_equal t s x ht hs]
    exact congrArg Subtype.val (fiberOffsetEquiv s x hs k i).property
  · intro H
    have H' : levelAt s x (t.symm j)=k := by
      apply Subtype.ext
      change x.val (s (t.symm j)) = _
      rw [refining_values_equal s t x hs ht,t.apply_symm_apply]
      exact H
    obtain ⟨i,hi⟩ := (fiberOffsetEquiv s x hs k).surjective ⟨t.symm j,H'⟩
    exact ⟨i,(congrArg (fun y => t y.val) hi).trans (t.apply_symm_apply j)⟩

theorem strictly_before_block (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x) :
    orderPrefixSet t (fiberLo s x k).val = {i | k.val < x.val i} := by
  ext i
  let j := t.symm i
  have E : levelAt s x (fiberLo s x k)=k :=
    (Finset.mem_filter.mp (Finset.min'_mem (fiberPositions s x k) (fiberPositions_nonempty s x k))).2
  have EH : x.val (t (fiberLo s x k)) = k.val := by
    rw [refining_values_equal t s x ht hs]
    exact congrArg Subtype.val E
  constructor
  · intro H
    change j < fiberLo s x k at H
    change k.val < x.val i
    have J := ht H.le
    change x.val (t (fiberLo s x k)) ≤ x.val (t j) at J
    rw [EH] at J
    have Tj : t j=i := t.apply_symm_apply i
    rw [Tj] at J
    apply lt_of_le_of_ne J
    intro W
    have K : levelAt s x j=k := by
      apply Subtype.ext
      change x.val (s j)=_
      rw [refining_values_equal s t x hs ht,Tj]
      exact W.symm
    exact (not_le_of_gt H) ((fiber_interval s x hs k j).mp K).1
  · intro H
    change j < fiberLo s x k
    by_contra! h
    have J := ht h
    change x.val (t j) ≤ x.val (t (fiberLo s x k)) at J
    rw [t.apply_symm_apply,EH] at J
    exact (not_le_of_gt H) J

#print axioms strictly_before_block
end KiwiLean.Speyer.Structure.Cells
