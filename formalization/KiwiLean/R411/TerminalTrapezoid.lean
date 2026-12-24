import KiwiLean.R411.SecondInterior

/-! # A trapezoidal rule estimate for a stationary jet -/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)

variable {n m : ℕ} {a b c τ v : ℝ} {F g h j : ℝ → ℝ}

theorem trapezoid_error (hv : v ∈ Icc (0:ℝ) 1)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (j t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |j t-j u| ≤ τ*|t-u|) :
    |g v - g 0 - v*(h 0+h v)/2| ≤ τ*v^3/12 := by
  let R := fun t => g t - t*(h 0+h t)/2
  have hr (t : ℝ) : HasDerivAt R ((h t-h 0-t*j t)/2) t := by
    convert (hg t).sub (((hasDerivAt_id' t).mul ((hh t).const_add (h 0))).div_const 2) using 1
    ring
  have hf (t : ℝ) : HasDerivAt (fun y => τ*y^3/12) (τ*t^2/4) t := by
    convert (((hasDerivAt_id' t).pow 3).const_mul τ).div_const 12 using 1
    norm_num
    ring
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : |h t-h 0-t*j t| ≤ τ*t^2/2 := by
    have hh' := quadratic_remainder ht (x := 0) ⟨by norm_num,by norm_num⟩ hh hl
    rwa [show h 0-h t-j t*(0-t) = -(h t-h 0-t*j t) by ring,abs_neg,zero_sub,neg_sq] at hh'
  have h0 : (0:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hv' : v ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hv.1],hv.2⟩
  have h1 := right_mono h0 hv' hv.1 (fun t => (hf t).add (hr t))
    (fun t ht _ => by linarith [(abs_le.mp (he t ht)).1])
  have h2 := right_mono h0 hv' hv.1 (fun t => (hf t).sub (hr t))
    (fun t ht _ => by linarith [(abs_le.mp (he t ht)).2])
  simp only [Pi.add_apply,Pi.sub_apply,R] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem trapezoid (hv : v ∈ Icc (0:ℝ) 1) (hz : h v = 0)
    (hg : ∀ t, HasDerivAt g (h t) t) (hh : ∀ t, HasDerivAt h (j t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |j t-j u| ≤ τ*|t-u|) :
    |g v| ≤ |g 0| + v*|h 0|/2 + τ*v^3/12 := by
  have he := trapezoid_error hv hg hh hl
  rw [hz,add_zero] at he
  rw [abs_le] at he ⊢
  constructor
  · linarith only [he.1,neg_le_abs (g 0),mul_le_mul_of_nonneg_left (neg_le_abs (h 0)) hv.1]
  linarith only [he.2,le_abs_self (g 0),mul_le_mul_of_nonneg_left (le_abs_self (h 0)) hv.1]

theorem center_bound_of_hundred (hn : 100 ≤ n) (hm : n-4 ≤ m) (hk : m < n)
    (hf : JetClass n τ (-1) 1 F) (hb : 0 ≤ b)
    (hg : ∀ t, HasDerivAt (iteratedDeriv m F) (h t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |h t-h u| ≤ b*|t-u|) :
    |iteratedDeriv m F 0| ≤ sigma m + 0.525*(b/2 + |h 0|)/n := by
  rw [←add_zero (sigma m)]
  apply terminal_mean_of_hundred hn hm hk hf (by positivity) (abs_nonneg _)
  intro s hs
  refine ⟨-(s*h 0),by rw [abs_neg,abs_mul,hs,one_mul],?_⟩
  intro t ht
  have he := quadratic_remainder (d := 0) ⟨by norm_num,by norm_num⟩ ht hg hl
  have hh := neg_le_abs (s*(iteratedDeriv m F t - iteratedDeriv m F 0 - h 0*(t-0)))
  rw [abs_mul,hs,one_mul] at hh
  linarith only [he,hh]

theorem center_bound (hn : 256 ≤ n) (hm : n-3 ≤ m) (hk : m < n)
    (hf : JetClass n τ (-1) 1 F) (hb : 0 ≤ b)
    (hg : ∀ t, HasDerivAt (iteratedDeriv m F) (h t) t)
    (hl : ∀ t ∈ Icc (-1:ℝ) 1, ∀ u ∈ Icc (-1:ℝ) 1, |h t-h u| ≤ b*|t-u|) :
    |iteratedDeriv m F 0| ≤ sigma m + 0.515*(b/2 + |h 0|)/n := by
  rw [←add_zero (sigma m)]
  apply terminal_mean hn hm hk hf (by positivity) (abs_nonneg _)
  intro s hs
  refine ⟨-(s*h 0),by rw [abs_neg,abs_mul,hs,one_mul],?_⟩
  intro t ht
  have he := quadratic_remainder (d := 0) ⟨by norm_num,by norm_num⟩ ht hg hl
  have hh := neg_le_abs (s*(iteratedDeriv m F t - iteratedDeriv m F 0 - h 0*(t-0)))
  rw [abs_mul,hs,one_mul] at hh
  linarith only [he,hh]

#print axioms trapezoid
#print axioms center_bound_of_hundred
end KiwiLean.R411.Terminal
