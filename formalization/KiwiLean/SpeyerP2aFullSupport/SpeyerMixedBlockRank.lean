module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockMatroid
public import KiwiLean.SpeyerP2aFullSupport.SpeyerRankCuts

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def blockPrefix (s t : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (k : levelsOf s x) (q : ℕ) : Set (Fin (n+1)) :=
  {u | ∃ i : Fin (fiberSpan s x k+1), i.val < q ∧ blockEnumeration s t x hs k i=u}

theorem block_prefix_union (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x)
    (q : ℕ) (hq : q ≤ fiberSpan s x k+1) :
    {i | k.val < x.val i} ∪ blockPrefix s t x hs k q =
      orderPrefixSet t ((fiberLo s x k).val+q) := by
  rw [←strictly_before_block s t x hs ht k]
  ext u
  change (atPos t u < (fiberLo s x k).val ∨
    ∃ i : Fin (fiberSpan s x k+1), i.val<q ∧ blockEnumeration s t x hs k i=u) ↔ _
  change _ ↔ atPos t u < (fiberLo s x k).val+q
  constructor
  · rintro (H | ⟨i,hi,rfl⟩)
    · omega
    · have E : atPos t (blockEnumeration s t x hs k i) = (fiberLo s x k).val+i.val := by
        change (t.symm (t (fiberOffsetEquiv s x hs k i).val)).val = _
        rw [t.symm_apply_apply]
        rfl
      rw [E]
      omega
  · intro H
    by_cases h : atPos t u < (fiberLo s x k).val
    · exact Or.inl h
    · let i : Fin (fiberSpan s x k+1) := ⟨atPos t u-(fiberLo s x k).val,by omega⟩
      refine Or.inr ⟨i,by dsimp [i]; omega,?_⟩
      change t (fiberOffsetEquiv s x hs k i).val = u
      rw [←t.apply_symm_apply u]
      apply congrArg t
      apply Fin.ext
      change (fiberLo s x k).val+(atPos t u-(fiberLo s x k).val)=atPos t u
      omega

theorem block_rank_shift (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s t : FinOrder (n+1))
    (x : RealZeroSum n) (hs : refinesPoint s x) (ht : refinesPoint t x) (k : levelsOf s x)
    (q : ℕ) (hq : q ≤ fiberSpan s x k+1) :
    zRank (blockMatroid M x k.val) (blockPrefix s t x hs k q) +
      zRank M {i | k.val < x.val i} = zRank M (orderPrefixSet t ((fiberLo s x k).val+q)) := by
  let A : Set (Fin (n+1)) := {i | k.val < x.val i}
  let C : Set (Fin (n+1)) := {i | x.val i=k.val}
  let P := blockPrefix s t x hs k q
  have E : P ⊆ C := by
    rintro u ⟨i,_,rfl⟩
    change blockEnumeration s t x hs k i ∈ (blockMatroid M x k.val).E
    rw [←blockEnumeration_range M s t x hs ht k]
    exact mem_range_self i
  have HA : A ⊆ M.E := by rw [hM]; exact subset_univ _
  have HP : P ⊆ M.E \ A := by
    intro i hi
    have H := E hi
    refine ⟨hM ▸ mem_univ i,fun hj => ?_⟩
    change k.val < x.val i at hj
    change x.val i = k.val at H
    rw [H] at hj
    exact (lt_irrefl _ hj)
  have R : zRank (blockMatroid M x k.val) P = zRank (M ／ A) P := by
    unfold zRank
    exact congrArg (fun x : ℕ∞ => (x.toNat : ℤ)) ((M ／ A).restrict_eRk_eq E)
  rw [R, zRank_contract_add M HA HP,union_comm,block_prefix_union s t x hs ht k q hq]

#print axioms block_rank_shift
end KiwiLean.Speyer.Structure.Cells
