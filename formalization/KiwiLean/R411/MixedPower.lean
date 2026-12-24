import KiwiLean.R411.TerminalSpline

/-! # A sharp elementary estimate for the two-knot endpoint test -/
namespace KiwiLean.R411.Terminal
open Set Real Spline

variable {n : ℕ} {u μ x a : ℝ}

theorem mixed_power (hn : 2 ≤ n) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (n:ℝ)*a^(n-1)*x ≤ (a+x)^n/2 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  let c := ((n:ℝ)-1)/n
  have hc : 0 < c := by unfold c; positivity
  have he : c^(n-1) ≤ 1/2 := by
    have hh := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/((n:ℝ)-1) by
      linarith [show (0:ℝ) ≤ 1/((n:ℝ)-1) by positivity]) (n-1)
    rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,mul_one_div_cancel hp.ne',
      show 1+1/((n:ℝ)-1) = c⁻¹ by unfold c; field_simp; ring,inv_pow,
      show (1:ℝ)+1=2 by norm_num] at hh
    rwa [le_inv_comm₀ (by norm_num) (by positivity),←one_div] at hh
  let v := c*(a+x)
  have hv : 0 ≤ v := by unfold v; positivity
  have hh := pow_add_mul_le_add_pow ha (show 0 ≤ 2*a+(v-a) by linarith) (n-1)
  rw [add_sub_cancel,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,show n-1-1=n-2 by omega] at hh
  have h1 := mul_le_mul_of_nonneg_right hh (show 0 ≤ a+x by positivity)
  have h2 : v^(n-1)*(a+x) ≤ (a+x)^n/2 := by
    rw [show (a+x)^n = (a+x)^(n-1)*(a+x) by rw [←pow_succ,Nat.sub_add_cancel hn0]]
    unfold v
    rw [mul_pow,mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (a+x)^(n-1)*(a+x) by positivity)]
  refine le_trans ?_ (h1.trans h2)
  rw [show a^(n-1) = a^(n-2)*a by rw [←pow_succ,show n-2+1=n-1 by omega]]
  unfold v c
  field_simp
  linarith only [mul_nonneg (show 0 ≤ a^(n-2) by positivity) (sq_nonneg (a-((n:ℝ)-1)*x))]

theorem two_knot_half (hn : 2 ≤ n) (hu : 0 ≤ u) (hm : 1 ≤ μ) (he : μ^n = 2)
    (hx : 0 ≤ x) :
    0 ≤ profile 0 u (μ*u) n x ∧ profile 0 u (μ*u) n x ≤ (μ-1)*((μ*u)^n/2) := by
  let a := hinge (μ*u) x
  let b := μ * hinge u x
  have hm' : 0 < μ := by linarith
  have ha : 0 ≤ a := le_max_right _ _
  have hb : 0 ≤ b := mul_nonneg hm'.le (le_max_right _ _)
  have he' : profile 0 u (μ*u) n x = a^n-b^n := by
    have hz : hinge 0 x = 0 := max_eq_right (by linarith)
    rw [profile,hz,zero_pow (by omega : n ≠ 0),mul_zero]
    unfold b a
    rw [mul_pow,he]
    ring
  have hba : b ≤ a := by
    unfold b a hinge
    rw [mul_max_of_nonneg _ _ hm'.le,mul_zero]
    exact max_le_max (by nlinarith) le_rfl
  rw [he']
  refine ⟨sub_nonneg.mpr (pow_le_pow_left₀ hb hba _),?_⟩
  rcases le_total (μ*u) x with h|h
  · have h0 : a = 0 := max_eq_right (by linarith)
    rw [h0,zero_pow (by omega : n ≠ 0)]
    exact (sub_nonpos.mpr (by positivity)).trans (mul_nonneg (by linarith) (by positivity))
  have ha' : a = μ*u-x := max_eq_left (sub_nonneg.mpr h)
  have hh : a-b ≤ (μ-1)*x := by
    have := mul_le_mul_of_nonneg_left (le_max_left (u-x) (0:ℝ)) hm'.le
    unfold b hinge
    linarith
  have h1 := pow_add_mul_le_add_pow ha (show 0 ≤ 2*a+(b-a) by linarith) n
  have h2 := mixed_power hn ha hx
  rw [add_sub_cancel] at h1
  rw [show a+x = μ*u by linarith] at h2
  linarith only [h1,mul_le_mul_of_nonneg_left hh (show 0 ≤ (n:ℝ)*a^(n-1) by positivity),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hm)]

#print axioms two_knot_half
end KiwiLean.R411.Terminal
