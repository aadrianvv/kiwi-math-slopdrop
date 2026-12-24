import KiwiLean.R411.CollarGain

/-! # A quadratic minorant for the capped Chebyshev grid

A rational arctangent primitive bounds the sum of the reciprocal
quadratic. A tangent-line estimate controls the effect of the cap.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Real Set Finset

def grid (t : ℝ) := 1-Real.cos (π*t)

private theorem small_angle {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.33) :
    4.4*t^2 ≤ grid t := by
  let x := π*t/2
  have hp : 0 ≤ x := by unfold x; positivity
  have hb : x ≤ 0.52 := by unfold x; nlinarith [Real.pi_lt_d4]
  have hl : 1.49*t ≤ Real.sin x := by
    have hh := (abs_le.mp (Real.sin_bound
      (show |x| ≤ 1 by rw [abs_of_nonneg hp]; linarith))).1
    rw [abs_of_nonneg hp] at hh
    have h₃ := pow_le_pow_left₀ hp hb 2
    have h₅ := pow_le_pow_left₀ hp hb 4
    have hπ : 3.14*t ≤ 2*x := by unfold x; nlinarith [Real.pi_gt_d4]
    linarith only [hh,hπ,mul_le_mul_of_nonneg_right h₃ hp,mul_le_mul_of_nonneg_right h₅ hp,ht]
  rw [grid,show π*t = 2*x by unfold x; ring,Real.cos_two_mul_eq_one_sub]
  nlinarith [pow_le_pow_left₀ (by positivity) hl 2]

theorem grid_lower {t b : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hb : b ≤ 7/15) :
    min b (4.4*t^2) ≤ min b (grid t) := by
  rcases le_total t 0.33 with h|h
  · exact min_le_min le_rfl (small_angle ht.1 h)
  have he : grid 0.33 ≤ grid t := by
    exact sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right pi_pos.le ht.2) (mul_le_mul_of_nonneg_left h pi_pos.le)) _
  exact le_min (min_le_left _ _) ((min_le_left _ _).trans (hb.trans (le_trans
    (by norm_num : (7:ℝ)/15 ≤ 4.4*0.33^2) ((small_angle (by norm_num) le_rfl).trans he))))

private def area (k x : ℝ) := Real.arctan (7.4*x/k) / (0.592*k)

private theorem area_deriv (k x : ℝ) (hk : 0 < k) :
    HasDerivAt (area k) (1/(0.08*k^2+4.3808*x^2)) x := by
  have hh := (((hasDerivAt_id' x).const_mul 7.4).div_const k).arctan.div_const (0.592*k)
  convert hh using 1
  · rfl
  field_simp
  ring

theorem reciprocal_sum (k : ℝ) (hk : 0 < k) (m : ℕ) :
    ∑ i ∈ range m, 1/(0.08*k^2+4.4*(i:ℝ)^2) ≤ 1/(0.08*k^2)+2.654/k := by
  cases m with
  | zero => simp; positivity
  | succ m =>
    have hs (i : ℕ) : 1/(0.08*k^2+4.4*((i+1:ℕ):ℝ)^2) ≤ area k (i+1) - area k i := by
      obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (area k)
        (fun x => 1/(0.08*k^2+4.3808*x^2)) (show (i:ℝ) < i+1 by linarith)
        (fun x _ => (area_deriv k x hk).continuousAt.continuousWithinAt)
        (fun x _ => area_deriv k x hk)
      rw [add_sub_cancel_left,div_one] at he
      rw [←he,Nat.cast_add,Nat.cast_one]
      apply one_div_le_one_div_of_le (by positivity)
      have ht' : 0 ≤ t := (Nat.cast_nonneg i).trans ht.1.le
      nlinarith [ht.2]
    have hh := sum_le_sum (s := range m) (fun i _ => hs i)
    simp only [← Nat.cast_add_one] at hh
    rw [sum_range_sub (fun i : ℕ => area k i)] at hh
    have h₀ : area k 0 = 0 := by simp [area]
    have h₁ : area k m ≤ 2.654/k := by
      unfold area
      field_simp
      linarith [Real.arctan_lt_pi_div_two (7.4*m/k),Real.pi_lt_d4]
    rw [sum_range_succ',Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero]
    linarith only [hh,h₀,h₁]

theorem capped_aux {u b t : ℝ} (hu : 0 < u) (hub : u+b ≤ 0.55) (hb : 0 < b)
    (ht : t ∈ Icc (0:ℝ) 1) (hb' : b ≤ 7/15) :
    1/(u+min b (grid t)) ≤ 1/(u+4.4*t^2) + 1/(u+b) - (0.8625-1.1*t^2) := by
  have hl : 1/(u+min b (grid t)) ≤ 1/(u+min b (4.4*t^2)) :=
    one_div_le_one_div_of_le (by positivity) (add_le_add_right (grid_lower ht hb') _)
  have hh : 0.8625-1.1*t^2 ≤ 1/(u+b+4.4*t^2) := by
    have hd : 0 < u+b+4.4*t^2 := by positivity
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (u+b+4.4*t^2-2),mul_le_mul_of_nonneg_right hub hd.le]
  refine hl.trans ?_
  rcases le_total b (4.4*t^2) with h|h
  · rw [min_eq_left h]
    linarith [one_div_le_one_div_of_le (by positivity : 0 < u+4.4*t^2)
      (show u+4.4*t^2 ≤ u+b+4.4*t^2 by linarith)]
  · rw [min_eq_right h]
    linarith [one_div_le_one_div_of_le (by positivity : 0 < u+b)
      (show u+b ≤ u+b+4.4*t^2 by nlinarith)]

#print axioms reciprocal_sum
#print axioms capped_aux
end KiwiLean.R411.Collar
