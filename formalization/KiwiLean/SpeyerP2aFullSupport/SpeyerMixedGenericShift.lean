module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedChamberBounds

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem avoid_finite_linear_zeroes (s : Finset (V →ₗ[ℝ] ℝ)) (hs : 0 ∉ s) :
    ∃ x : V, ∀ L ∈ s, L x≠0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert p s hp ih =>
    obtain ⟨x,hx⟩ := ih (fun hb => hs (Finset.mem_insert_of_mem hb))
    by_cases h : p x=0
    · have hnp : p≠0 := fun e => hs (e ▸ Finset.mem_insert_self _ _)
      have hd : ∃ d : V, p d ≠ 0 := by
        by_contra!
        apply hnp
        ext t
        exact this t
      obtain ⟨d,hd⟩ := hd
      let F := (insert p s).image (fun L => -L x/L d)
      obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset F
      refine ⟨x+r•d,?_⟩
      intro L hL hzero
      rw [map_add,map_smul,smul_eq_mul] at hzero
      by_cases H : L d=0
      · rcases Finset.mem_insert.mp hL with rfl | hv'
        · exact hd H
        · exact hx _ hv' (by simpa [H] using hzero)
      · have R : r=-L x/L d := (eq_div_iff H).mpr (by linarith)
        exact hr (Finset.mem_image.mpr ⟨L,hL,R.symm⟩)
    · exact ⟨x,fun v hv => (Finset.mem_insert.mp hv).elim (fun E => E ▸ h) (hx v)⟩

#print axioms avoid_finite_linear_zeroes
end KiwiLean.Speyer.Structure.Cells
