import KiwiLean.R411.NodeDilation

/-! # Dilation to a stationary node for k ≤ n/4

The arctangent estimate provides a gap at most 0.064 in the central
region. Closer to the endpoint the first node suffices, since the
contraction is measured relative to the opposite endpoint.
-/
namespace KiwiLean.R411.Quarter
open Central Set Real NearLarge
open Spline (sigma D)

variable {n k m : ℕ} {u : Fin m → ℝ} {x y t : ℝ} {F : ℝ → ℝ}

theorem threshold (hn : 100 ≤ n) (hk : 4*k ≤ n)
    (ht : t ∈ Icc (0.07*scale n k) (scale n k)) :
    (n:ℝ)^2*width (scale n k) t + scale n k ≤
      2*scale n k*potential k (scale n k) (speed n k) t := by
  have hb := scale_pos (show k < n by omega)
  have he : scale n k * (speed n k + ((k:ℝ)+1)^2/scale n k) = (n:ℝ)^2 := by
    rw [mul_add,mul_comm _ (speed _ _),speed_eq (by omega),mul_div_cancel₀ _ hb.ne',gap]
    ring
  have hw : 0.135 * scale n k ≤ width (scale n k) t := by
    rw [width_coord hb]
    have hx := (coord_bounds hb ⟨le_trans (by positivity) ht.1,ht.2⟩).1
    have hu : coord (scale n k) t ≤ 0.93 := by
      rw [coord,sub_le_comm,le_div_iff₀ hb]
      linarith [ht.1]
    nlinarith [mul_le_mul_of_nonneg_left (show (coord (scale n k) t)^2 ≤ 0.865 by
      nlinarith) hb.le]
  have h : 2*(k:ℝ)*(k+1)+1 ≤ 0.135*(n:ℝ)^2 := by
    nlinarith [show 100 ≤ (n:ℝ) by exact_mod_cast hn,show 4*(k:ℝ) ≤ n by exact_mod_cast hk]
  unfold potential
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left h hb.le,congrArg (· * width (scale n k) t) he]

theorem nearby (hn : 100 ≤ n) (hk : 4*k ≤ n)
    (ht : t ∈ Icc (0.14*scale n k) (scale n k))
    (he : ∀ s, Equation u k (scale n k) (speed n k) s) :
    ∃ s ∈ Icc (t-0.064*scale n k) t, Q u s = 0 := by
  let B := scale n k
  let a := t-0.064*B
  let φ := argument u k B n
  have hb : 0 < B := scale_pos (by omega)
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 0.07*B ≤ a := by unfold a B; linarith [ht.1]
  have ha : a < t := by unfold a; linarith
  by_contra! h
  have hd (s : ℝ) (hs : s ∈ Icc a t) : DifferentiableAt ℝ φ s ∧
      deriv φ s ≤ -(n:ℝ)/(2*B) :=
    argument_slope hb (by linarith) ⟨by linarith [hs.1],hs.2.trans ht.2⟩ (he s)
      (h s hs) (threshold hn hk ⟨hl.trans hs.1,hs.2.trans ht.2⟩)
  obtain ⟨s,hs,hφ⟩ := exists_deriv_eq_slope φ ha
    (fun s hs => (hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ioo_subset_Icc_self hs)).1.differentiableWithinAt)
  have hv := (hd s (Ioo_subset_Icc_self hs)).2
  rw [hφ,div_le_div_iff₀ (by linarith : 0 < t-a) (by positivity)] at hv
  have hlo : -(π/2) < φ t := Real.neg_pi_div_two_lt_arctan _
  have hhi : φ a < π/2 := Real.arctan_lt_pi_div_two _
  have hh : -(0.032*(n:ℝ)) < φ t - φ a := by linarith [Real.pi_lt_d4]
  have hw := mul_lt_mul_of_pos_right hh hb
  unfold a at hv hw
  linarith only [hv,hw]

theorem dilate (hk : k < n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hδ : y-x ≤ 0.08*(1+x))
    (hz : (Polynomial.derivative^[k+1] (Polynomial.Chebyshev.T ℝ n)).eval y = 0) :
    |iteratedDeriv k F x| ≤
      Real.exp (0.08*k) * |(Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ n)).eval y| := by
  let v := (1+y)/(1+x)
  have hv : 1 ≤ v := by unfold v; rw [one_le_div (by positivity)]; linarith
  have hv' : v ≤ Real.exp 0.08 := by
    unfold v
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : 0 < v := by linarith
  have hg := hf.contraction (by omega) ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ hv⟩
  have h := nodal_comparison hk _ hg y ⟨by linarith,hy⟩ (Or.inr hz)
  have hy0 := hx.trans hxy
  have he : v⁻¹-1+v⁻¹*y = x := by unfold v; field_simp; ring
  rw [rescale_jet hf.1 hk,he,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [mul_comm (0.08:ℝ),Real.exp_nat_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv' _) (abs_nonneg _))

#print axioms nearby
#print axioms dilate
end KiwiLean.R411.Quarter
