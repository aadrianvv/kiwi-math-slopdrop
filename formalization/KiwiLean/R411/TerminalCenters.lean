import KiwiLean.R411.TerminalTrapezoid

/-! # Interior stationary jets of order n−3 and n−4 -/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)

variable {n : ℕ} {v τ : ℝ} {F : ℝ → ℝ}

theorem terminal_centers (hn : 100 ≤ n) (hτ : 0 ≤ τ) (hf : JetClass n τ (-1) 1 F) :
    let S := sigma n/n
    let h := iteratedDeriv (n-2) F
    |h 0| ≤ 0.006*S+0.0054*τ ∧
    |iteratedDeriv (n-3) F 0| ≤ 0.0015*S+0.0041*τ ∧
    |iteratedDeriv (n-4) F 0| ≤ 0.0016*S+0.0042*τ := by
  let S := sigma n/n
  let f := iteratedDeriv (n-4) F
  let g := iteratedDeriv (n-3) F
  let h := iteratedDeriv (n-2) F
  let j := iteratedDeriv (n-1) F
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hS : 0 < S := by unfold S; positivity
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-4) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-4+1 = n-3 by omega] at hg
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-3) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (t : ℝ) : HasDerivAt h (j t) t := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  have hs2 : sigma (n-2) ≤ 0.0026*S := by
    rw [sigma_second (by omega)]
    unfold S
    field_simp
    linarith
  have hs3 : sigma (n-3) ≤ 0.00002*S := by
    rw [show n-3 = n-2-1 by omega,sigma_prev (by omega),Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_ofNat,div_le_iff₀ (by positivity)]
    nlinarith
  have hs4 : sigma (n-4) ≤ 0.00002*S := by
    apply le_trans _ hs3
    rw [show n-4 = n-3-1 by omega,sigma_prev (by omega),Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_ofNat]
    exact div_le_self (by unfold sigma; positivity) (by linarith)
  have hj : |j 0| ≤ 0.5*S + 0.515*τ := by
    refine (abs_penultimate_of_hundred hn hτ hf ⟨le_rfl,by positivity⟩).trans (add_le_add ?_ ?_)
    · unfold S
      field_simp
      norm_num
    rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_right (by field_simp; linarith) hτ
  have hm (x : ℝ) (hx : 0 ≤ x) : 0.525*x/n ≤ 0.00525*x := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hh0 : |h 0| ≤ 0.006*S + 0.0054*τ := by
    refine (center_bound_of_hundred hn (by omega) (by omega) hf hτ hh hf.2.2).trans ?_
    linarith only [hm (τ/2 + |j 0|) (by positivity),hj,hs2,hS,hτ]
  let U := 0.5*S + 1.515*τ
  have hb (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖deriv h t‖ ≤ U := by
    rw [(hh t).deriv,Real.norm_eq_abs]
    have hu := hf.2.2 t ht 0 ⟨by norm_num,by norm_num⟩
    change |j t-j 0| ≤ _ at hu
    rw [sub_zero] at hu
    have he := abs_add_le (j t-j 0) (j 0)
    rw [sub_add_cancel] at he
    unfold U
    linarith only [he,hj,hu,mul_le_of_le_one_right hτ (abs_le.mpr ht)]
  have hl (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
      |h t - h u| ≤ U*|t-u| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hh t).differentiableAt) hb hu ht
  have hg0 : |g 0| ≤ 0.0015*S + 0.0041*τ := by
    have hU : 0 ≤ U := by unfold U; positivity
    refine (center_bound_of_hundred hn (by omega) (by omega) hf hU hg hl).trans ?_
    have he := hm (U/2 + |h 0|) (by positivity)
    unfold U at he ⊢
    linarith only [he,hh0,hs3,hS,hτ]
  refine ⟨hh0,hg0,?_⟩
  let V := 0.506*S+1.521*τ
  have hb' (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : ‖deriv g t‖ ≤ V := by
    rw [(hg t).deriv,Real.norm_eq_abs]
    have hu := hl t ht 0 ⟨by norm_num,by norm_num⟩
    rw [sub_zero] at hu
    have he := abs_add_le (h t-h 0) (h 0)
    rw [sub_add_cancel] at he
    have hv := mul_le_of_le_one_right (show 0 ≤ U by unfold U; positivity) (abs_le.mpr ht)
    unfold U at hu hv
    unfold V
    linarith only [he,hh0,hu,hv,hτ]
  have hl' (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
      |g t - g u| ≤ V*|t-u| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun t _ => (hg t).differentiableAt) hb' hu ht
  have hV : 0 ≤ V := by unfold V; positivity
  refine (center_bound_of_hundred hn (by omega) (by omega) hf hV hd hl').trans ?_
  have he := hm (V/2 + |g 0|) (by positivity)
  unfold V at he ⊢
  linarith only [he,hg0,hs4,hS,hτ]

#print axioms terminal_centers
end KiwiLean.R411.Terminal
