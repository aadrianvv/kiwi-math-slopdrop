import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.SupportCatalogue
import KiwiLean.S0047.PaddedMN

namespace KiwiLean.S0047
open Finset
noncomputable section

theorem fullCycleRows_eq_padded {n : ℕ} (u : Multiset ℕ) (hu : u ∈ reducedCycleTypes n) :
    fullCycleRows n u = padCycles n (insertionDesc u) := by
  let v := insertionDesc u
  have he : (v : Multiset ℕ)=u := by simp [v,insertionDesc_eq]
  have hsum : v.sum=u.sum := by simpa using congrArg Multiset.sum he
  have hv : v.Pairwise (· ≥ ·) := by
    rw [show v=u.sort (· ≥ ·) from insertionDesc_eq u]
    exact Multiset.pairwise_sort _ _
  have hp : (padCycles n v).Pairwise (· ≥ ·) := by
    apply List.pairwise_append.mpr
    refine ⟨hv,?_,?_⟩
    · simp
    · intro a ha b hb
      have hb' : b=1 := List.eq_of_mem_replicate hb
      subst b
      exact (by have := ((mem_reducedCycleTypes_iff _ _).mp hu).2 a (he ▸ ha); omega)
  have hc : ((padCycles n v):Multiset ℕ) = (u + Multiset.replicate (n-u.sum) 1) := by
    change (v : Multiset ℕ) + Multiset.replicate (n-v.sum) 1 = _
    rw [he,hsum]
  unfold fullCycleRows
  rw [←hc]
  exact List.mergeSort_eq_self _ hp

#print axioms fullCycleRows_eq_padded
end
end KiwiLean.S0047
