import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform nonresonance bound for Fourier inversion of the terminal
geometric wing. It applies to every consecutive block, with arbitrary
initial phase and all frequencies up to Nyquist. The proof pairs terms
at a separation depending on the frequency, avoiding a nonuniform
Riemann-sum limit at the transition frequency. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open Finset Real

private theorem sine_pair (x y : ℝ) :
    sin (x-y)^2 ≤ 2*(sin x^2 + sin y^2) := by
  have hx := mul_le_mul_of_nonneg_left (cos_sq_le_one y) (sq_nonneg (sin x))
  have hy := mul_le_mul_of_nonneg_left (cos_sq_le_one x) (sq_nonneg (sin y))
  have h := sq_nonneg (sin x*cos y + cos x*sin y)
  rw [sin_sub]
  nlinarith

private theorem shifted_energy (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (N s : ℕ) (hs : s ≤ N) :
    ∑ i ∈ range N, f (s+i) ≤ ∑ j ∈ range (2*N), f j := by
  have h₀ : 0 ≤ ∑ i ∈ range s, f i := sum_nonneg (fun i _ => hf i)
  calc
    ∑ i ∈ range N, f (s+i) ≤ ∑ j ∈ range (s+N), f j := by
      rw [sum_range_add]; linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => hf j)

theorem shift_energy (N s : ℕ) (hs : s ≤ N) (a t : ℝ) :
    (N:ℝ)*sin ((s:ℝ)*t)^2 ≤
      4*∑ j ∈ range (2*N), sin (a+(j:ℝ)*t)^2 := by
  let f (i:ℕ) := sin (a+(i:ℝ)*t)^2
  have hf i : 0 ≤ f i := sq_nonneg _
  have each (i:ℕ) : sin ((s:ℝ)*t)^2 ≤ 2*(f (s+i)+f i) := by
    have H := sine_pair (a+((s+i:ℕ):ℝ)*t) (a+(i:ℝ)*t)
    have arg : a + ((s+i:ℕ):ℝ)*t - (a + (i:ℝ)*t) = (s:ℝ)*t := by
      rw [Nat.cast_add]; ring
    rw [arg] at H
    exact H
  have h := sum_le_sum (s:=range N) fun i _ => each i
  simp only [sum_const,card_range,nsmul_eq_mul,←mul_sum,sum_add_distrib] at h
  have h₁ := shifted_energy f hf N s hs
  have h₂ := shifted_energy f hf N 0 (Nat.zero_le _)
  simp only [Nat.zero_add] at h₂
  change _ ≤ 4*∑ j ∈ range (2*N), f j
  linarith

private theorem good_shift (N : ℕ) (hN:1≤N) {t : ℝ} (ht:0≤t) (ht':t≤π/2)
    (hmid:π/2≤(N:ℝ)*t) :
    ∃ s : ℕ, s ≤ N ∧ π/4 ≤ (s:ℝ)*t ∧ (s:ℝ)*t ≤ π/2 := by
  by_cases h : π/4 ≤ t
  · exact ⟨1,hN,by simpa using h, by simpa using ht'⟩
  have htpos : 0<t := lt_of_le_of_ne ht (by
    rintro rfl; simp at hmid; linarith [Real.pi_pos])
  let s := ⌊(π/2)/t⌋₊
  have ha := Nat.floor_le (show 0≤(π/2)/t by positivity)
  have hb := Nat.lt_floor_add_one ((π/2)/t)
  have top : (s:ℝ)*t ≤ π/2 := (le_div_iff₀ htpos).mp ha
  have bot : π/2 < ((s:ℝ)+1)*t := (div_lt_iff₀ htpos).mp hb
  have sn : (s:ℝ) ≤ N := (mul_le_mul_iff_left₀ htpos).mp (by simpa [mul_comm] using top.trans hmid)
  exact ⟨s,by exact_mod_cast sn,by nlinarith,top⟩

/-- Uniform two-scale bound in a block of length `2*N`:
a Gaussian window for small frequency and exponential damping outside it. -/
theorem consecutive_sine_energy (N : ℕ) (hN:1≤N) (a t : ℝ)
    (ht:0≤t) (ht':t≤π/2) :
    (N:ℝ)/16 * min 1 (((N:ℝ)*t)^2) ≤
      ∑ j ∈ range (2*N), sin (a+(j:ℝ)*t)^2 := by
  have n0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  by_cases h : (N:ℝ)*t ≤ π/2
  · have x0 : 0 ≤ (N:ℝ)*t := mul_nonneg n0 ht
    have hsin := Real.mul_le_sin x0 h
    have scale : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
    have hh := (mul_le_mul_of_nonneg_right scale x0).trans hsin
    have hs : (((N:ℝ)*t)/2)^2 ≤ sin ((N:ℝ)*t)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have K := shift_energy N N le_rfl a t
    have U := mul_le_mul_of_nonneg_left hs n0
    have V := mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (((N:ℝ)*t)^2)) n0
    linarith only [K,U,V]
  · obtain ⟨s,hs,low,hi⟩ := good_shift N hN ht ht' (le_of_not_ge h)
    have hsin := Real.mul_le_sin (show 0≤(s:ℝ)*t by positivity) hi
    have hsc : (1:ℝ)/2 ≤ 2/π*((s:ℝ)*t) := by
      have hh := mul_le_mul_of_nonneg_left low (show 0≤2/π by positivity)
      have e : (2/π)*(π/4)=(1:ℝ)/2 := by field_simp; norm_num
      linarith
    have hsq := pow_le_pow_left₀ (show 0≤(1:ℝ)/2 by norm_num) (hsc.trans hsin) 2
    have U := mul_le_mul_of_nonneg_left hsq n0
    have K := shift_energy N s hs a t
    have V := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (((N:ℝ)*t)^2)) n0
    linarith only [K,U,V]

#print axioms consecutive_sine_energy
end KiwiLean.R007.BlockFourier
