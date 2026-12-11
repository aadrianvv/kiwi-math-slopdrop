module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockRank

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped BigOperators Classical
variable {n : ℕ}

theorem block_index_rankJump (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x)
    (i : Fin (fiberSpan s x k+1)) :
    orderBasisFlag ((blockMatroid M x k.val).comap (blockEnumeration s t x hs k))
      (Equiv.refl _) i =
    orderBasisFlag M t (fiberOffsetEquiv s x hs k i).val := by
  let L := blockMatroid M x k.val
  let f := blockEnumeration s t x hs k
  let J := (fiberOffsetEquiv s x hs k i).val
  have E (q : ℕ) : f '' orderPrefixSet (Equiv.refl _) q = blockPrefix s t x hs k q := by
    ext u
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,hj,rfl⟩
  have H (q : ℕ) : zRank (L.comap f) (orderPrefixSet (Equiv.refl _) q) =
      zRank L (blockPrefix s t x hs k q) := by
    unfold zRank
    rw [eRk_comap,E]
  have A₁ := block_rank_shift M hM s t x hs ht k i.val i.isLt.le
  have A₂ := block_rank_shift M hM s t x hs ht k (i.val+1) i.isLt
  have B := takes_rank_increment (L.comap f) (orderPrefixSet (Equiv.refl _) i.val) i
  have C := takes_rank_increment M (orderPrefixSet t J.val) (t J)
  have hJ : J.val = (fiberLo s x k).val + i.val := rfl
  have E' : orderPrefixSet (Equiv.refl _) (i.val+1) = insert i (orderPrefixSet (Equiv.refl _) i.val) := orderPrefix_succ (Equiv.refl _) i
  rw [←E',H,H] at B
  rw [←orderPrefix_succ t J,hJ,add_assoc] at C
  change takes (L.comap f) (orderPrefixSet (Equiv.refl _) i.val) i =
    takes M (orderPrefixSet t J.val) (t J)
  rw [hJ]
  generalize h₁ : takes (L.comap f) (orderPrefixSet (Equiv.refl _) i.val) i = u at B ⊢
  generalize h₂ : takes M (orderPrefixSet t ((fiberLo s x k).val+i.val)) (t J)=v at C ⊢
  cases u <;> cases v <;> simp at B C ⊢ <;> dsimp only [L] at B <;> omega

#print axioms block_index_rankJump
end KiwiLean.Speyer.Structure.Cells
