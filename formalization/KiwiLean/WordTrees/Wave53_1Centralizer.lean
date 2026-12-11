import KiwiLean.WordTrees.Wave53_1Types

namespace KiwiLean.Wave53_1
open scoped BigOperators Nat
variable {X : Type*} [DecidableEq X] [Fintype X]

def cycleWeight (m : Multiset ℕ) : ℕ :=
  m.prod * ∏ k∈m.toFinset,(m.count k)!

theorem cycleWeight_add_ones (m : Multiset ℕ) (hm : ∀ k∈m, 2≤k) (t : ℕ) :
    cycleWeight (m+Multiset.replicate t 1)=
      t ! * (m.prod * ∏ n∈m.toFinset,(m.count n)!) := by
  classical
  have hmem : 1∉m := fun h => by have := hm 1 h; omega
  have hcount : m.count 1=0 := Multiset.count_eq_zero.mpr hmem
  by_cases ht : t=0
  · subst t
    simp [cycleWeight]
  have hf : (m + Multiset.replicate t 1).toFinset = insert 1 m.toFinset := by
    rw [Multiset.toFinset_add,Multiset.toFinset_replicate,ite_eq_right ht,Finset.union_singleton]
  have hno : 1∉m.toFinset := by simpa using hmem
  have hp : (m+Multiset.replicate t 1).prod=m.prod := by
    simp
  rw [cycleWeight,hp,hf,Finset.prod_insert hno,Multiset.count_add,Multiset.count_replicate_self,hcount,zero_add]
  have he : (∏ k∈m.toFinset,((m+Multiset.replicate t 1).count k)!) =
      ∏ k∈m.toFinset,(m.count k)! := by
    apply Finset.prod_congr rfl
    intro k hk
    have hk' : k≠1 := by
      have h := hm k (Multiset.mem_toFinset.mp hk)
      omega
    simp [Multiset.count_add,Multiset.count_replicate,Ne.symm hk']
  rw [he]
  ring

theorem cycles_type_multiplicity (σ : Equiv.Perm X) :
    (Finset.univ.filter (fun τ : Equiv.Perm X => cycleSizes τ=cycleSizes σ)).card =
      (Fintype.card X)! / cycleWeight (cycleSizes σ) := by
  have he : (Finset.univ.filter (fun τ : Equiv.Perm X => cycleSizes τ=cycleSizes σ)) =
      Finset.univ.filter (fun τ : Equiv.Perm X => τ.cycleType=σ.cycleType) := by
    ext τ
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,cycleSizes_perm]
    constructor
    · intro h
      simpa only [Equiv.Perm.filter_parts_partition_eq_cycleType] using
        congrArg (Multiset.filter (fun n => 2≤n)) h
    · intro h
      rw [Equiv.Perm.parts_partition,Equiv.Perm.parts_partition,h,
        ←Equiv.Perm.sum_cycleType,←Equiv.Perm.sum_cycleType,h]
  rw [he,Equiv.Perm.card_of_cycleType,ite_eq_left
      ⟨σ.sum_cycleType_le,fun _ h => Equiv.Perm.two_le_of_mem_cycleType h⟩,
    cycleSizes_perm,Equiv.Perm.parts_partition,
    cycleWeight_add_ones _ (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h),Equiv.Perm.sum_cycleType]
  congr 1
  ring

#print axioms cycles_type_multiplicity
end KiwiLean.Wave53_1
