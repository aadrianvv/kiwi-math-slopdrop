module

public import KiwiLean.Audit1_1Disk
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact Fourier expansions of signs on the half-integer lattice. -/

@[expose] public section
namespace KiwiLean.Audit1_1

open Real Finset

/-- The triangular exponent on the bilateral lattice. -/
def triangularInt (u : ℤ) : ℤ := u*(u+1)/2

@[simp] theorem triangularInt_natCast (u : ℕ) : triangularInt u = triangular u := by
  simp [triangularInt, triangular]

private theorem triangularInt_shift_four (u k : ℤ) :
    triangularInt (u+4*k) = triangularInt u + 2*(k*(2*u+4*k+1)) := by
  unfold triangularInt
  rw [show (u+4*k)*(u+4*k+1) = u*(u+1) + 2*(2*(k*(2*u+4*k+1))) by ring]
  rw [Int.add_mul_ediv_left _ _ (by decide)]

/-- The exponential kernel on the period-eight grid. -/
noncomputable def grid8Exp (t : ℝ) : ℂ :=
  Complex.exp (((2*π*t/8:ℝ):ℂ)*Complex.I)

private theorem neg_one_phase_cos_small (r : ℤ) (hr0 : 0 ≤ r) (hr4 : r < 4) :
    (-1:ℝ)^triangularInt r = √2 * Real.cos (π*((r:ℝ)+1/2)/2) := by
  have hs : √2*(√2/2) = 1 := by
    rw [← mul_div_assoc, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs' : √2 * -(√2/2) = -1 := by rw [mul_neg, hs]
  interval_cases r
  · norm_num [triangularInt]
    rw [show π*(1/2)/2 = π/4 by ring, Real.cos_pi_div_four, hs]
  · norm_num [triangularInt]
    rw [show π*(3/2)/2 = π-π/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four, hs']
  · norm_num [triangularInt]
    rw [show π*(5/2)/2 = π/4+π by ring, Real.cos_add_pi, Real.cos_pi_div_four, hs']
  · norm_num [triangularInt]
    rw [show π*(7/2)/2 = 2*π-π/4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four, hs]

/-- The cosine identity for the minus-one triangular phase. -/
theorem neg_one_phase_cos (u : ℤ) :
    (-1:ℝ)^triangularInt u = √2 * Real.cos (π*((u:ℝ)+1/2)/2) := by
  let r := u%4
  let k := u/4
  have hru : u = r+4*k := by
    dsimp [r,k]
    omega
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have h4 : r < 4 := Int.emod_lt_of_pos _ (by decide)
  have hbase := neg_one_phase_cos_small r h0 h4
  conv_lhs =>
    rw [hru, triangularInt_shift_four, zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
    rw [(show Even (2*(k*(2*r+4*k+1))) from ⟨k*(2*r+4*k+1), two_mul _⟩).neg_one_zpow,
      mul_one]
  rw [hbase]
  have he : π*((u:ℝ)+1/2)/2 = π*((r:ℝ)+1/2)/2 + (k:ℝ)*(2*π) := by
    have hcast : (u:ℝ) = (r:ℝ)+4*(k:ℝ) := by exact_mod_cast hru
    rw [hcast]
    ring
  rw [he, Real.cos_add_int_mul_two_pi]

/-- The two exact Fourier modes of the minus-one phase. -/
theorem neg_one_phase_exp (u : ℤ) :
    (-1:ℂ)^triangularInt u =
      (grid8Exp (2*((u:ℝ)+1/2)) + grid8Exp (-2*((u:ℝ)+1/2))) / (√2:ℂ) := by
  have h := congrArg (fun t : ℝ => (t:ℂ)) (neg_one_phase_cos u)
  push_cast [Complex.ofReal_cos] at h
  rw [h, grid8Exp, grid8Exp,
    show 2*π*(2*((u:ℝ)+1/2))/8 = π*((u:ℝ)+1/2)/2 by ring,
    show 2*π*(-2*((u:ℝ)+1/2))/8 = -(π*((u:ℝ)+1/2)/2) by ring,
    Complex.ofReal_neg, ← Complex.two_cos]
  have hsq : (√2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : (√2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply (eq_div_iff hn).mpr
  rw [mul_right_comm, ← pow_two, hsq]
  push_cast
  rfl

#print axioms neg_one_phase_exp

private theorem triangularInt_shift_eight (u k : ℤ) :
    triangularInt (u+8*k) = triangularInt u + 4*(k*(2*u+8*k+1)) := by
  unfold triangularInt
  rw [show (u+8*k)*(u+8*k+1) = u*(u+1) + 2*(4*(k*(2*u+8*k+1))) by ring]
  rw [Int.add_mul_ediv_left _ _ (by decide)]

private theorem I_zpow_four : Complex.I ^ (4 : ℤ) = 1 := by
  rw [show (4:ℤ) = 2*2 by decide, zpow_mul]
  norm_num [Complex.I_sq]

private theorem imag_phase_period (u k : ℤ) :
    Complex.I ^ triangularInt (u+8*k) = Complex.I ^ triangularInt u := by
  rw [triangularInt_shift_eight, zpow_add₀ Complex.I_ne_zero, zpow_mul, I_zpow_four,
    one_zpow, mul_one]

private theorem imag_phase_shift_four (u : ℤ) :
    Complex.I ^ triangularInt (u+4) = -Complex.I ^ triangularInt u := by
  have h := triangularInt_shift_four u 1
  have ht : triangularInt (u+4) = triangularInt u + (4*(u+2)+2) := by
    simpa only [mul_one, one_mul, show (2:ℤ)*(2*u+4+1) = 4*(u+2)+2 by ring] using h
  rw [ht, zpow_add₀ Complex.I_ne_zero, zpow_add₀ Complex.I_ne_zero, zpow_mul,
    I_zpow_four, one_zpow, one_mul]
  norm_num [Complex.I_sq]

private theorem grid8Exp_add (x y : ℝ) :
    grid8Exp (x+y) = grid8Exp x * grid8Exp y := by
  unfold grid8Exp
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem grid8Exp_mul_nat (n : ℕ) (t : ℝ) :
    grid8Exp ((n:ℝ)*t) = grid8Exp t ^ n := by
  unfold grid8Exp
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem grid8Exp_eight_mul (k : ℤ) : grid8Exp ((8*k:ℤ):ℝ) = 1 := by
  convert Complex.exp_int_mul_two_pi_mul_I k using 1
  unfold grid8Exp
  congr 1
  push_cast
  ring

private theorem grid8Exp_int_eq_one (k : ℤ) : grid8Exp k = 1 ↔ 8 ∣ k := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp h
    have hi := congrArg Complex.im hr
    have hi' : 2*π*(k:ℝ)/8 = (r:ℝ)*(2*π) := by
      simpa [Complex.mul_im, Complex.mul_re] using hi
    have he : 2*π*((k:ℝ)/8-(r:ℝ)) = 0 := by linarith only [hi']
    have hz := (mul_eq_zero.mp he).resolve_left (by positivity : 2*π ≠ 0)
    refine ⟨r, ?_⟩
    have hr' : (k:ℝ) = 8*(r:ℝ) := by linarith only [hz]
    exact_mod_cast hr'
  · rintro ⟨r, rfl⟩
    exact grid8Exp_eight_mul r

private theorem grid8Exp_ortho (k : ℤ) :
    (∑ s ∈ range 8, grid8Exp ((s:ℝ)*(k:ℝ))) = if 8 ∣ k then 8 else 0 := by
  simp_rw [grid8Exp_mul_nat]
  by_cases h : 8 ∣ k
  · simp [h, (grid8Exp_int_eq_one k).mpr h]
  · rw [ite_eq_right h]
    have hne : grid8Exp k - 1 ≠ 0 := sub_ne_zero.mpr (fun e => h ((grid8Exp_int_eq_one k).mp e))
    have h8 : (grid8Exp k)^8 = 1 := by
      rw [← grid8Exp_mul_nat]
      simpa only [Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat] using grid8Exp_eight_mul k
    have hh := geom_sum_mul (grid8Exp k) 8
    rw [h8, sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right hne

theorem imagFrame_eq_grid (s : ℤ) :
    imagFrame s = (∑ u ∈ range 8, Complex.I^(triangularInt u) *
      grid8Exp (-(s:ℝ)*((u:ℝ)+1/2)))/8 := by
  unfold imagFrame
  congr 1
  apply sum_congr rfl
  intro u _
  simp only [triangularInt_natCast, zpow_natCast]
  rw [grid8Exp, show -2*π*(s:ℝ)*((u:ℝ)+1/2)/8 =
    2*π*(-(s:ℝ)*((u:ℝ)+1/2))/8 by ring]

/-- The shifted period-eight DFT reconstructs the triangular imaginary phase. -/
theorem imag_phase_dft (u : ℤ) :
    Complex.I^triangularInt u = ∑ s ∈ range 8, imagFrame (s:ℤ) *
      grid8Exp ((s:ℝ)*((u:ℝ)+1/2)) := by
  let f (v : ℤ) := Complex.I^triangularInt v
  have hc : (∑ s ∈ range 8, imagFrame (s:ℤ)*grid8Exp ((s:ℝ)*((u:ℝ)+1/2))) =
      (∑ v ∈ range 8, f v * (∑ s ∈ range 8, grid8Exp ((s:ℝ)*((u-(v:ℤ):ℤ):ℝ)))) / 8 := by
    simp_rw [imagFrame_eq_grid, Int.cast_natCast, div_mul_eq_mul_div, ← sum_div, sum_mul]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    rw [mul_assoc, ← grid8Exp_add, Int.cast_sub, Int.cast_natCast]
    congr 2
    ring
  rw [hc]
  simp_rw [grid8Exp_ortho]
  let r := (u%8).toNat
  have hrCast : (r:ℤ) = u%8 := Int.toNat_of_nonneg (Int.emod_nonneg u (by decide))
  have hr : r ∈ range 8 := by
    have hlt := Int.emod_lt_of_pos u (by decide : (0:ℤ)<8)
    rw [← hrCast] at hlt
    exact mem_range.mpr (by exact_mod_cast hlt)
  rw [sum_eq_single_of_mem r hr]
  · have hdvd : (8:ℤ) ∣ u-r := by omega
    rw [ite_eq_left hdvd, mul_div_cancel_right₀ _ (by norm_num)]
    have hu : u = (r:ℤ)+8*(u/8) := by omega
    change f u = f r
    conv_lhs => rw [hu]
    exact imag_phase_period r (u/8)
  · intro v hv hne
    have hv8 : v < 8 := mem_range.mp hv
    have hdvd : ¬ (8:ℤ) ∣ u-v := by omega
    rw [ite_eq_right hdvd, mul_zero]

#print axioms imag_phase_dft

/-- The anti-period after a shift by four kills every even Fourier mode. -/
theorem imagFrame_even_zero {s : ℤ} (hs : Even s) : imagFrame s = 0 := by
  obtain ⟨k,hk⟩ := hs
  have hcast : (s:ℝ) = (k:ℝ)+(k:ℝ) := by exact_mod_cast hk
  let f (u : ℕ) := Complex.I^(triangularInt u) * grid8Exp (-(s:ℝ)*((u:ℝ)+1/2))
  have hf (u : ℕ) : f (4+u) = -f u := by
    have harg : -(s:ℝ)*(((4+u:ℕ):ℝ)+1/2) =
        -(s:ℝ)*((u:ℝ)+1/2) + ((8*(-k):ℤ):ℝ) := by
      push_cast
      rw [hcast]
      ring
    have hphase : Complex.I^triangularInt (4+u:ℕ) = -Complex.I^triangularInt u := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_comm (4:ℤ)] using
        imag_phase_shift_four (u:ℤ)
    change Complex.I^triangularInt (4+u:ℕ) * grid8Exp (-(s:ℝ)*(((4+u:ℕ):ℝ)+1/2)) = _
    rw [hphase,harg,grid8Exp_add,grid8Exp_eight_mul,mul_one]
    exact neg_mul _ _
  rw [imagFrame_eq_grid]
  change (∑ u ∈ range (4+4), f u)/8 = _
  rw [sum_range_add]
  simp_rw [hf, sum_neg_distrib, add_neg_cancel, zero_div]

/-- Only the four odd modes occur in the imaginary triangular phase. -/
theorem imag_phase_dft_odd (u : ℤ) :
    Complex.I^triangularInt u = ∑ r : Fin 4, imagFrame (2*(r.val:ℤ)+1) *
      grid8Exp ((2*(r.val:ℝ)+1)*((u:ℝ)+1/2)) := by
  rw [imag_phase_dft]
  have h0 : imagFrame 0 = 0 := imagFrame_even_zero (by decide)
  have h2 : imagFrame 2 = 0 := imagFrame_even_zero (by decide)
  have h4 : imagFrame 4 = 0 := imagFrame_even_zero (by decide)
  have h6 : imagFrame 6 = 0 := imagFrame_even_zero (by decide)
  norm_num [Fin.sum_univ_succ, sum_range_succ, h0, h2, h4, h6]
  ring

#print axioms imag_phase_dft_odd
end KiwiLean.Audit1_1
