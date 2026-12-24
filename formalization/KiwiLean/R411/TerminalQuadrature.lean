import KiwiLean.R411.TerminalCenters

/-! # Integrating the trapezoid error at a stationary point

The asymmetric quadrature formula below eliminates the cubic coefficient.
Only the Lipschitz bound on the third derivative enters the error term.
-/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)
variable {n : ℕ} {v τ : ℝ} {F f g h j : ℝ → ℝ}

theorem stationary_quadrature (hv : v ∈ Icc (0:ℝ) 1) (hz : g v = 0)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (j t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |j t-j u| ≤ τ*|t-u|) :
    |f v| ≤ |f 0| + 2*v*|g 0|/3 + v^2*|h 0|/6 + τ*v^4/72 := by
  let R := fun t => f t - t*(2*g 0+g t)/3 - t^2*h 0/6
  have hr (t : ℝ) : HasDerivAt R (2*(g t-g 0-t*(h 0+h t)/2)/3) t := by
    convert ((hf t).sub (((hasDerivAt_id' t).mul ((hg t).const_add (2*g 0))).div_const 3)).sub
      ((((hasDerivAt_id' t).pow 2).mul_const (h 0)).div_const 6) using 1
    norm_num
    ring
  have hb (t : ℝ) : HasDerivAt (fun y => τ*y^4/72) (τ*t^3/18) t := by
    convert (((hasDerivAt_id' t).pow 4).const_mul τ).div_const 72 using 1
    norm_num
    ring
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (hp : 0 ≤ t) :=
    abs_le.mp (trapezoid_error ⟨hp,ht.2⟩ hg hh hl)
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hv' : v ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hv.1],hv.2⟩
  have h1 := right_mono h0 hv' hv.1 (fun t => (hb t).add (hr t))
    (fun t ht hp => by linarith [(he t ht hp).1])
  have h2 := right_mono h0 hv' hv.1 (fun t => (hb t).sub (hr t))
    (fun t ht hp => by linarith [(he t ht hp).2])
  simp only [Pi.add_apply,Pi.sub_apply,R,hz] at h1 h2
  rw [abs_le]
  constructor
  · linarith only [h1,neg_le_abs (f 0),mul_le_mul_of_nonneg_left (neg_le_abs (g 0)) hv.1,
      mul_le_mul_of_nonneg_left (neg_le_abs (h 0)) (sq_nonneg v)]
  linarith only [h2,le_abs_self (f 0),mul_le_mul_of_nonneg_left (le_abs_self (g 0)) hv.1,
    mul_le_mul_of_nonneg_left (le_abs_self (h 0)) (sq_nonneg v)]

theorem fourth_interior (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) 1)
    (hz : iteratedDeriv (n-3) F v = 0) :
    |iteratedDeriv (n-4) F v| ≤ 0.006*sigma n/n + 0.024*τ := by
  let f := iteratedDeriv (n-4) F
  let g := iteratedDeriv (n-3) F
  let h := iteratedDeriv (n-2) F
  let j := iteratedDeriv (n-1) F
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-4) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-4+1 = n-3 by omega] at hg
  have hg (t : ℝ) : HasDerivAt g (h t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-3) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (t : ℝ) : HasDerivAt h (j t) t := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  refine (stationary_quadrature hv hz hd hg hh hf.2.2).trans ?_
  obtain ⟨hh0,hg0,hf0⟩ := terminal_centers hn hτ hf
  have hs : 0 < sigma n := by unfold sigma; positivity
  rw [show 0.006*sigma n/n = 0.006*(sigma n/n) by ring]
  linarith only [hh0,hg0,hf0,hτ,show 0 ≤ sigma n/n by positivity,
    mul_le_of_le_one_left (abs_nonneg (g 0)) hv.2,
    mul_le_of_le_one_left (abs_nonneg (h 0)) (pow_le_one₀ hv.1 hv.2 (n := 2)),
    mul_le_of_le_one_right hτ (pow_le_one₀ hv.1 hv.2 (n := 4))]

#print axioms fourth_interior
end KiwiLean.R411.Terminal
