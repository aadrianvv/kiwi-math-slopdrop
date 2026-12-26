import KiwiLean.R007.CellSums
import KiwiLean.R007.FixedSizeArrays
/-! Literal row/column partial sums in Durfee coordinates: the shift is kd,
and each actual column of height i contributes min(k,i). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram Finset
def cutHom (k:ℕ) : Multiset ℕ →+ ℕ where
  toFun p := (p.map (min k)).sum
  map_zero' := by simp
  map_add' a b := by simp
def cappedMass {d:ℕ}(k:ℕ)(v:Fin d→ℕ):ℕ := ∑i:Fin d,min k (i.val+1)*v i
theorem cut_bag {d:ℕ}(k:ℕ)(v:Fin d→ℕ) : cutHom k (bag v)=cappedMass k v := by
  rw [bag,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((Multiset.replicate (v i) (i.val+1)).map (min k)).sum = _
  simp [Nat.mul_comm]
theorem cut_columns (μ:YoungDiagram)(k:ℕ): cutHom k (columnParts μ)=rowPrefix μ k := by
  have E:firstRows μ k = (range (μ.rowLen 0)).biUnion
      (fun j=>range (min k (μ.colLen j)) ×ˢ ({j}:Finset ℕ)) := by
    ext ⟨i,j⟩
    simp only [firstRows,mem_filter,mem_biUnion,mem_product,mem_range,mem_singleton,lt_min_iff]
    constructor
    · rintro ⟨h,hi⟩
      exact ⟨j,mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl h),⟨hi,mem_iff_lt_colLen.mp h⟩,rfl⟩
    · rintro ⟨j,_,⟨h,g⟩,rfl⟩
      exact ⟨mem_iff_lt_colLen.mpr g,h⟩
  have dis:((range (μ.rowLen 0):Finset ℕ):Set ℕ).PairwiseDisjoint
      (fun j=>range (min k (μ.colLen j)) ×ˢ ({j}:Finset ℕ)) := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z a b
    exact ne ((mem_singleton.mp (mem_product.mp a).2).symm.trans (mem_singleton.mp (mem_product.mp b).2))
  rw [rowPrefix_card,E,Finset.card_biUnion dis]
  simp only [card_product,card_range,card_singleton,mul_one]
  change ((columnParts μ).map (min k)).sum = _
  simp [columnParts,rowLens,Finset.sum_eq_multiset_sum,Finset.range_val,Multiset.range,List.map_map,Function.comp_def]
theorem glue_row_small (d:ℕ)(r l:Thin d)(i:ℕ)(hi:i<d):
    (glue d r l).rowLen i=d+r.val.rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [←mem_iff_lt_rowLen,glue_mem,mem_iff_lt_rowLen]
  by_cases h:j<d <;> omega
theorem glue_prefix_small (d:ℕ)(r l:Thin d)(k:ℕ)(hk:k≤d):
    rowPrefix (glue d r l) k=k*d+rowPrefix r.val k := by
  unfold rowPrefix
  calc (∑i∈range k,(glue d r l).rowLen i) = ∑i∈range k,(d+r.val.rowLen i) :=
          Finset.sum_congr rfl fun i hi=>glue_row_small d r l i ((mem_range.mp hi).trans_le hk)
       _ = _ := by simp [Finset.sum_add_distrib]
theorem array_prefix_rows (d:ℕ)(v:ArrayPair d)(k:ℕ)(hk:k≤d):
    rowPrefix ((sideArrays d).symm v).val k=k*d+cappedMass k v.1 := by
  change rowPrefix (glue d (arrayShape v.1) (arrayShape v.2)) k=_
  rw [glue_prefix_small _ _ _ _ hk,←cut_columns,arrayShape_parts,cut_bag]
theorem array_prefix_columns (d:ℕ)(v:ArrayPair d)(k:ℕ)(hk:k≤d):
    colPrefix ((sideArrays d).symm v).val k=k*d+cappedMass k v.2 := by
  change colPrefix (glue d (arrayShape v.1) (arrayShape v.2)) k=_
  rw [←prefix_transpose,glue_transpose,glue_prefix_small _ _ _ _ hk,←cut_columns,
    arrayShape_parts,cut_bag]
#print axioms cut_columns
#print axioms array_prefix_rows
#print axioms array_prefix_columns
end KiwiLean.R007