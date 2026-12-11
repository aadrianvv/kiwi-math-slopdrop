module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedCellStep

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]

theorem feasible_active_direction (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x d : V} (hx : x∈cell a b) (hd : ∀ i∈active a b x, 0 ≤ a i d) :
    ∃ t : ℝ, 0 < t ∧ x+t•d∈cell a b := by
  let T := Finset.univ.filter (fun i => a i d < 0)
  let τ (i : I) := (a i x-b i)/(-a i d)
  by_cases hT : T.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T τ hT
    have hjd : a j d < 0 := (Finset.mem_filter.mp hj).2
    have hb : b j < a j x := lt_of_le_of_ne (hx j) (fun H => not_le_of_gt hjd
      (hd _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symm⟩)))
    have ht : 0 < τ j := div_pos (sub_pos.mpr hb) (neg_pos.mpr hjd)
    refine ⟨τ j,ht,?_⟩
    intro i
    rw [map_add,map_smul,smul_eq_mul]
    by_cases H : a i d < 0
    · have hh := hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      change τ j ≤ (a i x-b i)/(-a i d) at hh
      have hh' := (le_div_iff₀ (neg_pos.mpr H)).mp hh
      linarith
    · exact le_add_of_le_of_nonneg (hx i) (mul_nonneg ht.le (le_of_not_gt H))
  · refine ⟨1,zero_lt_one,?_⟩
    intro i
    rw [map_add,map_smul,one_smul]
    exact le_add_of_le_of_nonneg (hx i)
      (le_of_not_gt (fun h => hT ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))

noncomputable def celUnit {J : Type*} (j : J) : J → ℝ := @Pi.single J (fun _ => ℝ) _ (Classical.decEq J) j 1

theorem active_chart_objective {J : Type*} [Fintype J]
    (e : V ≃ₗ[ℝ] (J → ℝ)) (L : V →ₗ[ℝ] ℝ) (d : V) :
    L d = ∑ j : J, L (e.symm (celUnit j)) * e d j := by
  have E : e d = ∑ j : J, e d j • celUnit j := by
    funext j
    simp [Finset.sum_apply,celUnit,Pi.single_apply]
  conv_lhs => rw [←e.symm_apply_apply d,E]
  simp [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem is_cell_min_iff_normal_coords (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : V} (hx : x∈cell a b) (e : V ≃ₗ[ℝ] (↥(active a b x) → ℝ))
    (he : ∀ d j, e d j = a j.val d) (L : V →ₗ[ℝ] ℝ) :
    (∀ y∈cell a b, L x ≤ L y) ↔
      ∀ j : ↥(active a b x), 0 ≤ L (e.symm (celUnit j)) := by
  constructor
  · intro hm j
    let d := e.symm (celUnit j)
    have hdir (i) (hi : i∈active a b x) : 0 ≤ a i d := by
      rw [←he d ⟨i,hi⟩]
      simp only [d,LinearEquiv.apply_symm_apply,celUnit,Pi.single_apply]
      split <;> norm_num
    obtain ⟨t,ht,htx⟩ := feasible_active_direction a b hx hdir
    have H := hm _ htx
    rw [map_add,map_smul,smul_eq_mul] at H
    exact nonneg_of_mul_nonneg_right (by linarith) ht
  · intro hm y hy
    have H := active_chart_objective e L (y-x)
    rw [map_sub] at H
    apply sub_nonneg.mp
    rw [H]
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hm j)
    rw [he,map_sub]
    exact sub_nonneg.mpr (le_of_eq_of_le (Finset.mem_filter.mp j.property).2 (hy _))

#print axioms is_cell_min_iff_normal_coords
end KiwiLean.Speyer.Structure.Cells
