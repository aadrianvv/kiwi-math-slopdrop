import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- Choose rational coordinates in prescribed intervals, avoiding all ties
for finitely many directional ratios. One coordinate is fixed at 1. -/
theorem finite_ratio_box_generic {σ ι : Type*}
    (I : Finset ι) (V : ι→σ→ℚ) (S : Finset σ) (r : σ) (hr : r∉S)
    (L U : σ→ℚ) (hLU : ∀ i∈S,L i<U i) :
    ∃ q : σ→ℚ, q r=1 ∧ (∀ i∈S,L i<q i ∧ q i<U i) ∧
      ∀ v∈I,∀ i∈insert r S,∀ j∈insert r S,i≠j →
        V v i≠0 → V v j≠0 → q i*V v j≠q j*V v i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,rfl,by simp,by simp⟩
  | insert i S hi ih =>
    have hir : i≠r := fun h => hr (h ▸ Finset.mem_insert_self i S)
    have hS : r∉S := fun h => hr (Finset.mem_insert_of_mem h)
    obtain ⟨q,hq,hqI,hqD⟩ := ih hS (fun j hj => hLU j (Finset.mem_insert_of_mem hj))
    let J := insert r S
    let B := (I ×ˢ J).image (fun z => q z.2*V z.1 i/V z.1 z.2)
    have Hinf : (Set.Ioo (L i) (U i)).Infinite := Set.Ioo_infinite (hLU i (Finset.mem_insert_self _ _))
    obtain ⟨a,ha,hnot⟩ : ∃ a∈Set.Ioo (L i) (U i),a∉B := by
      by_contra! h
      exact Hinf (B.finite_toSet.subset h)
    let Q := Function.update q i a
    have hQ (j : σ) (hj : j≠i) : Q j=q j := Function.update_of_ne hj _ _
    have hiQ : Q i=a := Function.update_self _ _ _
    have hN (v : ι) (hv : v∈I) (j : σ) (hj : j∈J) (hVj : V v j≠0) :
        a*V v j≠q j*V v i := by
      intro he
      apply hnot
      exact Finset.mem_image.mpr ⟨(v,j),Finset.mem_product.mpr ⟨hv,hj⟩,(eq_div_iff hVj).mpr he |>.symm⟩
    refine ⟨Q,(hQ r hir.symm).trans hq,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hiQ]
      · rw [hQ j (fun h => hi (h ▸ hj))]
        exact hqI j hj
    · intro v hv j hj k hk hjk hjV hkV
      have hh (j : σ) : j∈insert r (insert i S) ↔ j=i ∨ j∈J := by
        simp [J,or_left_comm]
      rcases (hh j).mp hj with rfl | hj
      · rw [hiQ,hQ k hjk.symm]
        exact hN v hv k (((hh k).mp hk).resolve_left hjk.symm) hkV
      · rcases (hh k).mp hk with rfl | hk
        · rw [hiQ,hQ j hjk]
          exact (hN v hv j (((hh j).mp hj).resolve_left hjk) hjV).symm
        · have hnoti : i∉J := by simp [J,hir,hi]
          rw [hQ j (fun h => hnoti (h ▸ hj)),hQ k (fun h => hnoti (h ▸ hk))]
          exact hqD v hv j hj k hk hjk hjV hkV

#print axioms finite_ratio_box_generic
end KiwiLean.P3a
