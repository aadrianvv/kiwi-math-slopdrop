import KiwiLean.P6a.GridVolume
import Mathlib

/-! The three-point clique body has grid volume at most 1/6.
The genuine clique constraint is needed here; the pair-only body is larger. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Finset Filter
open scoped Topology
noncomputable section

private def workPrefix (x : Fin 3 → ℕ) : Finset ℕ :=
  {x 0,x 0+x 1+1,x 0+x 1+x 2+2}

private theorem prefix_injective : Function.Injective workPrefix := by
  intro x y he
  have hx0 : x 0 ∈ workPrefix y := he ▸ (mem_insert_self _ _)
  have hy0 : y 0 ∈ workPrefix x := he.symm ▸ (mem_insert_self _ _)
  have h0 : x 0 = y 0 := by
    simp only [workPrefix,mem_insert,mem_singleton] at hx0 hy0
    rcases hx0 with h|h|h <;> rcases hy0 with h'|h'|h' <;> omega
  have hx2 : x 0+x 1+x 2+2 ∈ workPrefix y := he ▸ (by simp [workPrefix])
  have hy2 : y 0+y 1+y 2+2 ∈ workPrefix x := he.symm ▸ (by simp [workPrefix])
  have h2 : x 0+x 1+x 2+2 = y 0+y 1+y 2+2 := by
    simp only [workPrefix,mem_insert,mem_singleton] at hx2 hy2
    rcases hx2 with h|h|h <;> rcases hy2 with h'|h'|h' <;> omega
  have hx1 : x 0+x 1+1 ∈ workPrefix y := he ▸ (by simp [workPrefix])
  simp only [workPrefix,mem_insert,mem_singleton] at hx1
  have h1 : x 1 = y 1 := by rcases hx1 with h|h|h <;> omega
  have h2' : x 2 = y 2 := by omega
  funext i
  fin_cases i <;> assumption

theorem triangle_grid_bound (K : ℕ) :
    (grid (⊤ : SimpleGraph (Fin 3)) K).card ≤ (K+3).choose 3 := by
  rw [← card_range (K+3),← card_powersetCard]
  apply card_le_card_of_injOn workPrefix
  · intro x hx
    have H := mem_grid.mp hx (univ : Finset (Fin 3)) (by simp)
    rw [Fin.sum_univ_three] at H
    exact mem_powersetCard.mpr ⟨fun v hv ↦ by
      simp only [workPrefix,mem_insert,mem_singleton] at hv
      apply mem_range.mpr
      rcases hv with h|h|h <;> omega,
      by
        unfold workPrefix
        rw [card_insert_of_notMem (show x 0 ∉ ({x 0+x 1+1,x 0+x 1+x 2+2} : Finset ℕ) by simp only [mem_insert,mem_singleton]; omega),
          card_pair (show x 0+x 1+1 ≠ x 0+x 1+x 2+2 by omega)]⟩
  · exact prefix_injective.injOn

private theorem choose3 (K : ℕ) :
    (K+3).choose 3 * 6 = (K+3)*(K+2)*(K+1) := by
  calc
    _ = ((K+3).choose 3 * 3) * 2 := by ring
    _ = ((K+3).choose 2 * 2) * (K+1) := by
      rw [Nat.choose_succ_right_eq]
      rw [show K+3-2=K+1 by omega]
      ring
    _ = ((K+3).choose 1 * (K+2)) * (K+1) := by
      rw [Nat.choose_succ_right_eq,show K+3-1=K+2 by omega]
    _ = _ := by simp

theorem triangle_clique_volume :
    gridVolume (⊤ : SimpleGraph (Fin 3)) ≤ 1/6 := by
  have H (r : ℝ) : Tendsto (fun n : ℕ ↦ 1+r/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := r)).div_atTop tendsto_natCast_atTop_atTop)
  have ht := (((H 3).mul (H 2)).mul (H 1)).div_const (6:ℝ)
  simp only [mul_one] at ht
  refine le_of_tendsto_of_tendsto (gridVolume_limit _) ht ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  simp only [Fintype.card_fin]
  have hc : ((K+3).choose 3:ℝ)*6 = ((K:ℝ)+3)*(K+2)*(K+1) := by exact_mod_cast choose3 K
  have hd : ((grid (⊤ : SimpleGraph (Fin 3)) K).card:ℝ) ≤ ((K+3).choose 3:ℝ) := by
    exact_mod_cast triangle_grid_bound K
  refine (div_le_div_of_nonneg_right hd (by positivity)).trans_eq ?_
  field_simp
  nlinarith only [hc]

#print axioms triangle_clique_volume
end
end KiwiLean.P6b
