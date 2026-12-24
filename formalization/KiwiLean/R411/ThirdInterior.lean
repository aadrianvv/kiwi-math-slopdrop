import KiwiLean.R411.TerminalCenters

/-! # Interior stationary jets of order n−3 -/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)

variable {n : ℕ} {v τ : ℝ} {F : ℝ → ℝ}

theorem third_interior_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) 1)
    (hz : iteratedDeriv (n-2) F v = 0) :
    |iteratedDeriv (n-3) F v| ≤ 0.0015*(sigma n/n) + 0.0041*τ +
      v*(0.006*(sigma n/n)+0.0054*τ)/2 + τ*v^3/12 := by
  let g := iteratedDeriv (n-3) F
  let h := iteratedDeriv (n-2) F
  let j := iteratedDeriv (n-1) F
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-3) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (t : ℝ) : HasDerivAt h (j t) t := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  obtain ⟨hh0,hg0,_⟩ := terminal_centers hn hτ hf
  refine (trapezoid hv hz hg hh hf.2.2).trans ?_
  linarith only [hg0,mul_le_mul_of_nonneg_left hh0 hv.1]

theorem third_interior (hn : 256 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) 1)
    (hz : iteratedDeriv (n-2) F v = 0) :
    |iteratedDeriv (n-3) F v| ≤ 0.005*sigma n/n + 1.5*τ/n + τ*v^3/12 := by
  let g := iteratedDeriv (n-3) F
  let h := iteratedDeriv (n-2) F
  let j := iteratedDeriv (n-1) F
  have hn0 : 0 < n := by omega
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-3) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (t : ℝ) : HasDerivAt h (j t) t := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  have hs2 : sigma (n-2) ≤ 0.001*sigma n/n := by
    rw [sigma_second (by omega)]
    field_simp
    linarith
  have hs3 : sigma (n-3) ≤ 0.001*sigma n/n := by
    apply le_trans _ hs2
    rw [show n-3 = n-2-1 by omega,sigma_prev (by omega),Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_ofNat]
    exact div_le_self (by unfold sigma; positivity) (by linarith)
  have hj : |j 0| ≤ 0.002*sigma n + 0.51*τ := by
    refine (abs_penultimate hn hτ hf ⟨le_rfl,by positivity⟩).trans (add_le_add ?_ ?_)
    · field_simp
      linarith
    rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_right (by field_simp; linarith) hτ
  have hh0 : |h 0| ≤ 0.003*sigma n/n + τ/n := by
    refine (center_bound hn (by omega) (by omega) hf hτ hh hf.2.2).trans ?_
    have he := mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 0.515)
    field_simp at hs2 ⊢
    linarith only [hs2,he,hs,hτ]
  let U := 0.002*sigma n + 1.51*τ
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
  have hg0 : |g 0| ≤ 0.003*sigma n/n + τ/n := by
    refine (center_bound hn (by omega) (by omega) hf (by unfold U; positivity) hg hl).trans ?_
    have hh' : |h 0| ≤ 0.001*sigma n + 0.01*τ := by
      refine hh0.trans (add_le_add ?_ ?_)
      · field_simp
        linarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    unfold U
    field_simp at hs3 ⊢
    linarith only [hs3,hh',hs,hτ]
  refine (trapezoid hv hz hg hh hf.2.2).trans ?_
  have hv' := mul_le_of_le_one_left (abs_nonneg (h 0)) hv.2
  change |g 0| + v*|h 0|/2 + _ ≤ _
  rw [show 1.5*τ/n = 1.5*(τ/n) by ring,show 0.005*sigma n/n = 0.005*(sigma n/n) by ring]
  rw [show 0.003*sigma n/n = 0.003*(sigma n/n) by ring] at hg0 hh0
  linarith only [hg0,hh0,hv',show 0 ≤ sigma n/n by positivity]

#print axioms third_interior_of_hundred
end KiwiLean.R411.Terminal
