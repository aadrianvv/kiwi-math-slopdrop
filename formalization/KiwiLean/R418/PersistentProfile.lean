import KiwiLean.R418.SingletonCutBase
import KiwiLean.R418.PatchCut

/-! Persistent named cuts have two nonempty sides and a genuine residual break. Shared
by the finite anchored-bank construction and the independent contact-thinning argument. -/
namespace KiwiLean.R418
open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

theorem SplitProfile.sides {I : ι → α} {y : α} (C : SplitProfile G I y) (hy : y ∈ PersistentPatch G I) :
    C.L.Nonempty ∧ C.R.Nonempty ∧ ¬OrbitIndiscernibleOn G I (C.L ∪ C.R) {y} := by
  classical
  have fail := hy C.omitted.toFinset
  rw [Set.Finite.coe_toFinset,compl_compl] at fail
  refine ⟨?_,?_,fail⟩
  · by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    apply fail; intro n p q hp hq
    apply C.same _ _ _ hp hq
    simp [leftCount,he]
  · by_contra h
    apply fail; intro n p q hp hq
    apply C.same _ _ _ hp hq
    have H (f : Fin n ↪o ι) (hf : ∀ j, f j ∈ C.L ∪ C.R) : leftCount C.L f = n := by
      have sub (x : ι) (hx : x ∈ indexBlock f) : x ∈ C.L := by
        obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact (hf j).resolve_right (fun HH => h ⟨_,HH⟩)
      rw [leftCount,Finset.filter_true_of_mem sub,indexBlock_card]
    rw [H p hp,H q hq]

#print axioms SplitProfile.sides
end KiwiLean.R418
