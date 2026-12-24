import KiwiLean.R411.NodeDilation

/-! # A tighter dilation bound for the first three orders

Increasing the frequency in the arctangent estimate to 1.375 n
allows a gap of 0.046 and a contraction loss of at most 1.046ᵏ.
-/
namespace KiwiLean.R411.Narrow
open Central Set Real NearLarge
open Spline (sigma D)

variable {n k m : ℕ} {u : Fin m → ℝ} {x y t : ℝ} {F : ℝ → ℝ}

theorem threshold (hn : 100 ≤ n) (hk : k ≤ 3)
    (ht : t ∈ Icc (0.03*scale n k) (scale n k)) :
    (1.375*(n:ℝ))^2*width (scale n k) t + scale n k ≤
      2*scale n k*potential k (scale n k) (speed n k) t := by
  have hb := scale_pos (show k < n by omega)
  have he : scale n k * (speed n k + ((k:ℝ)+1)^2/scale n k) = (n:ℝ)^2 := by
    rw [mul_add,mul_comm _ (speed _ _),speed_eq (by omega),mul_div_cancel₀ _ hb.ne',gap]
    ring
  have hw : 0.059 * scale n k ≤ width (scale n k) t := by
    rw [width_coord hb]
    have hx := (coord_bounds hb ⟨le_trans (by positivity) ht.1,ht.2⟩).1
    have hu : coord (scale n k) t ≤ 0.97 := by
      rw [coord,sub_le_comm,le_div_iff₀ hb]
      linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left (show (coord (scale n k) t)^2 ≤ 0.941 by
      nlinarith) hb.le]
  have h : 2*(k:ℝ)*(k+1)+1 ≤ 0.006*(n:ℝ)^2 := by
    nlinarith [show 100 ≤ (n:ℝ) by exact_mod_cast hn,show (k:ℝ) ≤ 3 by exact_mod_cast hk]
  unfold potential
  linarith only [mul_nonneg hb.le (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left hw (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left h hb.le,congrArg (· * width (scale n k) t) he]

theorem nearby (hn : 100 ≤ n) (hk : k ≤ 3)
    (ht : t ∈ Icc (0.08*scale n k) (scale n k))
    (he : ∀ s, Equation u k (scale n k) (speed n k) s) :
    ∃ s ∈ Icc (t-0.046*scale n k) t, Q u s = 0 := by
  let B := scale n k
  let a := t-0.046*B
  let φ := argument u k B (1.375*n)
  have hb : 0 < B := scale_pos (by omega)
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 0.03*B ≤ a := by unfold a B; linarith [ht.1]
  have ha : a < t := by unfold a; linarith
  by_contra! h
  have hd (s : ℝ) (hs : s ∈ Icc a t) : DifferentiableAt ℝ φ s ∧
      deriv φ s ≤ -(1.375*n)/(2*B) :=
    argument_slope hb (by linarith) ⟨by linarith [hs.1],hs.2.trans ht.2⟩ (he s)
      (h s hs) (threshold hn hk ⟨hl.trans hs.1,hs.2.trans ht.2⟩)
  obtain ⟨s,hs,hφ⟩ := exists_deriv_eq_slope φ ha
    (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).1.differentiableWithinAt)
  have hv := (hd s (Ioo_subset_Icc_self hs)).2
  rw [hφ,div_le_div_iff₀ (by linarith : 0 < t-a) (by positivity)] at hv
  have hlo : -(π/2) < φ t := Real.neg_pi_div_two_lt_arctan _
  have hhi : φ a < π/2 := Real.arctan_lt_pi_div_two _
  have hh : -(0.031625*(n:ℝ)) < φ t - φ a := by linarith [Real.pi_lt_d4]
  have hw := mul_lt_mul_of_pos_right hh hb
  unfold a at hv hw
  linarith only [hv,hw]

theorem dilate (hk : k < n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hδ : y-x ≤ 0.046*(1+x))
    (hz : (Polynomial.derivative^[k+1] (Polynomial.Chebyshev.T ℝ n)).eval y = 0) :
    |iteratedDeriv k F x| ≤
      (1.046:ℝ)^k * |(Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ n)).eval y| := by
  let v := (1+y)/(1+x)
  have hv : 1 ≤ v := by unfold v; rw [one_le_div (by positivity)]; linarith
  have hv' : v ≤ 1.046 := by
    unfold v
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : 0 < v := by linarith
  have hg := hf.contraction (by omega) ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ hv⟩
  have h := nodal_comparison hk _ hg y ⟨by linarith,hy⟩ (Or.inr hz)
  have hy0 := hx.trans hxy
  have he : v⁻¹-1+v⁻¹*y = x := by unfold v; field_simp; ring
  rw [rescale_jet hf.1 hk,he,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv' _) (abs_nonneg _))

#print axioms nearby
#print axioms dilate
end KiwiLean.R411.Narrow
