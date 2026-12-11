module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockFlags

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def refining_block_equiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    {t : FinOrder (n+1) // refinesPoint t x} ≃
      (∀ k : levelsOf s x, FixedOrder (fiberSpan s x k+1)) :=
  (refining_fiber_equiv s x hs).trans
    (Equiv.piCongrRight (fun k => (fiberOffsetEquiv s x hs k).symm.permCongr))

theorem blockEnumeration_refine (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x) :
    blockEnumeration s t x hs k =
      blockEnumeration s s x hs k ∘ (refining_block_equiv s x hs ⟨t,ht⟩ k) := by
  funext i
  let e := fiberOffsetEquiv s x hs k
  let p := refining_fiber_equiv s x hs ⟨t,ht⟩ k
  change t (e i).val = s (e (e.symm (p (e i)))).val
  rw [e.apply_symm_apply]
  change t (e i).val = s (s.symm (t (e i).val))
  rw [s.apply_symm_apply]

theorem localBlockLabels_refine (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ)
    (k : levelsOf s x) :
    localBlockLabels s t x hs z k =
      localBlockLabels s s x hs z k ∘ (refining_block_equiv s x hs ⟨t,ht⟩ k) :=
  congrArg (z ∘ ·) (blockEnumeration_refine s t x hs ht k)

noncomputable def canonicalBlock (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (k : levelsOf s x) :
    Matroid (Fin (fiberSpan s x k+1)) :=
  (blockMatroid M x k.val).comap (blockEnumeration s s x hs k)

theorem canonicalBlock_ground (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (k : levelsOf s x) :
    (canonicalBlock M s x hs k).E=univ :=
  chart_ground _ _ (blockEnumeration_range M s s x hs hs k)

theorem canonicalBlock_orderFlag (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x)
    (k : levelsOf s x) (i : Fin (fiberSpan s x k+1)) :
    orderBasisFlag (canonicalBlock M s x hs k) (refining_block_equiv s x hs ⟨t,ht⟩ k) i =
    orderBasisFlag M t (fiberOffsetEquiv s x hs k i).val := by
  rw [←block_index_rankJump M hM s t x hs ht k]
  unfold canonicalBlock
  rw [chart_jump,chart_jump,←blockEnumeration_refine s t x hs ht k]
  rfl

#print axioms blockEnumeration_refine
end KiwiLean.Speyer.Structure.Cells
