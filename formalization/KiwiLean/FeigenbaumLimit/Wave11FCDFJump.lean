import KiwiLean.FeigenbaumLimit.Wave11FCDFLimit

namespace KiwiLean.Wave11F
open Matrix KiwiLean.Feigenbaum Filter
open scoped BigOperators Topology
noncomputable section

def feigEigs (n : ℕ) := (adjacency_hermitian n).eigenvalues

theorem cdf_as_sum (n : ℕ) (x : ℝ) :
    cdf n x = (∑ i : Vert n, if feigEigs n i≤x then (1:ℝ) else 0) / ((2:ℝ)^n+1) := by
  classical
  unfold cdf
  rw [eigCount_eq_low (adjacency_hermitian n),Fintype.card_subtype]
  rw [Finset.card_filter,Nat.cast_sum]
  simp only [feigEigs,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  congr 1

theorem finite_jump_bound (n : ℕ) (hn : 2≤n) (x : ℝ) :
    ∃ δ > 0, ∀ y, |y-x|<δ → |cdf n y-cdf n x|≤1/((2:ℝ)^n+1) := by
  classical
  let d (i : Vert n) : ℝ := if feigEigs n i=x then 1 else |feigEigs n i-x|
  have hp (i : Vert n) : 0<d i := by
    unfold d
    split
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr ‹feigEigs n i≠x›)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d (Finset.univ_nonempty (α:=Vert n))
  refine ⟨d i,hp i,?_⟩
  intro y hy
  let a (j : Vert n) : ℝ := if feigEigs n j≤y then 1 else 0
  let b (j : Vert n) : ℝ := if feigEigs n j≤x then 1 else 0
  have H (j : Vert n) : |a j-b j| ≤ if feigEigs n j=x then 1 else 0 := by
    by_cases h : feigEigs n j=x
    · simp only [ite_eq_left h]
      unfold a b
      split <;> split <;> norm_num
    · have hJ := hy.trans_le (hi j (Finset.mem_univ _))
      have hδ : d j=|feigEigs n j-x| := ite_eq_right h
      rw [hδ] at hJ
      have hyJ := abs_lt.mp hJ
      have E : feigEigs n j≤y ↔ feigEigs n j≤x := by
        rcases lt_or_gt_of_ne h with hlt|hlt
        · rw [abs_of_neg (sub_lt_zero.mpr hlt)] at hyJ
          exact ⟨fun _ => hlt.le,fun _ => by linarith⟩
        · rw [abs_of_pos (sub_pos.mpr hlt)] at hyJ
          exact ⟨fun Y => by linarith,fun X => by linarith⟩
      simp [a,b,E,h]
  have HE : (∑ j : Vert n, if feigEigs n j=x then (1:ℝ) else 0)≤1 := by
    by_cases hz : ∃ j,feigEigs n j=x
    · obtain ⟨j,hj⟩ := hz
      rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro l _ hl
        have hI : feigEigs n l≠x := fun e => hl (feigenbaum_eigenvalues_injective (Or.inr hn) (e.trans hj.symm))
        simp [hI]
      · simp
    · simp [not_exists.mp hz]
  rw [cdf_as_sum,cdf_as_sum,←sub_div,abs_div,abs_of_pos (show (0:ℝ)<(2:ℝ)^n+1 by positivity),
    ←Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun j _ => H j)).trans HE)) (by positivity)

theorem limitCDF_continuous : Continuous limitCDF := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cdfRate_zero.eventually_lt_const (show 0<ε/3 by positivity))
  let n := max 2 N
  have hn : cdfRate n<ε/3 := hN n (le_max_right ..)
  obtain ⟨δ,hδ,H⟩ := finite_jump_bound n (le_max_left ..) x
  refine ⟨δ,hδ,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have Hx := cdf_limit_uniform_bound n x
  have Hy := cdf_limit_uniform_bound n y
  have Hxy := H y hy
  have h₀ : 0<(2:ℝ)^n := by positivity
  have hr : 1/((2:ℝ)^n+1)≤cdfRate n := by
    unfold cdfRate
    rw [div_pow,one_pow]
    have H := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) h₀ (by linarith : (2:ℝ)^n≤(2:ℝ)^n+1)
    rw [←mul_div_assoc,mul_one]
    exact H.trans (div_le_div_of_nonneg_right (by norm_num) h₀.le)
  calc
    _ = |(limitCDF y-cdf n y)+(cdf n y-cdf n x)+(cdf n x-limitCDF x)| := by congr 1; ring
    _ ≤ |limitCDF y-cdf n y|+|cdf n y-cdf n x|+|cdf n x-limitCDF x| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ < ε := by rw [abs_sub_comm (cdf n x)]; linarith

#print axioms limitCDF_continuous
end
end KiwiLean.Wave11F
