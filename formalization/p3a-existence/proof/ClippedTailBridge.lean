import ClippedDifferences
namespace KiwiLean.P3a
open scoped BigOperators
variable {ι J : Type*} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
theorem orthant_indicator_product (j u : ι→ℕ) :
    (if j≤u then (1:ℝ) else 0) = ∏ p, if j p≤u p then 1 else 0 := by
  classical
  by_cases h : j≤u
  · rw [ite_eq_left h]
    symm
    exact Finset.prod_eq_one fun p _ => ite_eq_left (h p)
  · rw [ite_eq_right h]
    obtain ⟨p,hp⟩ : ∃ p, ¬j p≤u p := by
      by_contra! hh
      exact h (fun p => hh p)
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

theorem clippedDifference_indicator (v u : ι→ℕ) :
    clippedDifference Finset.univ (fun j => if j≤u then 1 else 0) (v+1) =
      if v=u then (-1:ℝ)^Fintype.card ι else 0 := by
  classical
  let a (p : ι) : ℝ := if v p+1≤u p then 1 else 0
  let b (p : ι) : ℝ := if v p≤u p then 1 else 0
  have he : clippedDifference Finset.univ (fun j => if j≤u then 1 else 0) (v+1) = ∏ p, (a p-b p) := by
    rw [clippedDifference,Finset.prod_sub]
    apply Finset.sum_congr rfl
    intro T hT
    rw [orthant_indicator_product, ← Finset.prod_sdiff (Finset.mem_powerset.mp hT), ← mul_assoc]
    apply congrArg₂ (· * ·)
    · apply congrArg (fun x : ℝ => (-1:ℝ)^T.card * x)
      apply Finset.prod_congr rfl
      intro p hp
      have hh := (Finset.mem_sdiff.mp hp).2
      simp [unitShift,hh,a]
    · apply Finset.prod_congr rfl
      intro p hp
      simp [unitShift,hp,b]
  rw [he]
  have hpt (p : ι) : a p-b p = if v p=u p then -1 else 0 := by
    dsimp [a,b]
    by_cases h : v p=u p
    · rw [ite_eq_left h,ite_eq_right (by omega),ite_eq_left (by omega)]
      norm_num
    · rw [ite_eq_right h]
      by_cases hh : v p<u p
      · rw [ite_eq_left (by omega),ite_eq_left (by omega),sub_self]
      · rw [ite_eq_right (by omega),ite_eq_right (by omega),sub_self]
  simp_rw [hpt]
  by_cases hw : v=u
  · rw [ite_eq_left hw]
    simp [hw]
  · rw [ite_eq_right hw]
    obtain ⟨p,hp⟩ : ∃ p, v p≠u p := by
      by_contra! h
      exact hw (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)

theorem clippedDifference_indicator_mul (v u : ι→ℕ) (c : ℝ) :
    clippedDifference Finset.univ (fun j => if j≤u then c else 0) (v+1) =
      (if v=u then (-1:ℝ)^Fintype.card ι else 0) * c := by
  have H (j : ι→ℕ) : (if j≤u then c else 0) = ((if j≤u then 1 else 0):ℝ)*c := by
    split_ifs <;> simp
  simp_rw [H]
  rw [← clippedDifference_indicator v u]
  unfold clippedDifference
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  ring

/-- The mixed clipped difference of a finite Euler tail is its signed
ordinary coefficient. -/
theorem clippedDifference_finite_tail (S : Finset (ι→ℕ)) (r : (ι→ℕ)→ℝ) (v : ι→ℕ) :
    clippedDifference Finset.univ (fun j => ∑ u ∈ S, if j≤u then r u else 0) (v+1) =
      if v∈S then (-1:ℝ)^Fintype.card ι*r v else 0 := by
  rw [clippedDifference_linear_sum]
  simp_rw [clippedDifference_indicator_mul,ite_mul,zero_mul,Finset.sum_ite_eq]

/-- At the coefficient level, mixed differences turn the clipped radial
order equations into the same ordinary convolution as the Euler equation. -/
theorem clippedRadial_to_Euler [Fintype J] (a : J→(ι→ℕ)) (f : (ι→ℕ)→ℝ)
    (S : Finset (ι→ℕ)) (r : (ι→ℕ)→ℝ)
    (h : ∀ j, (∑ i, clippedShift (a i) f j) = ∑ u ∈ S, if j≤u then r u else 0) :
    ∀ v, (∑ i, if a i≤v then clippedDifference Finset.univ f (v-a i+1) else 0) =
      if v∈S then (-1:ℝ)^Fintype.card ι*r v else 0 := by
  intro v
  have H := congrArg (fun g => clippedDifference Finset.univ g (v+1)) (funext h)
  rw [clippedDifference_linear_sum,clippedDifference_finite_tail] at H
  simpa only [clippedDifference_shift_to_ordinary] using H

#print axioms clippedRadial_to_Euler
end KiwiLean.P3a
