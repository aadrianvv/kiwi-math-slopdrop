import KiwiLean.R411.HalfLineKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Monotonicity of the spectral phase slope

Pair complementary exponents before differentiating. The derivative
of each pair divided by 1+xⁿ has the right sign on the whole cutoff
interval. The proof uses n x + xⁿ ≤ n−1 there. -/
noncomputable section
namespace KiwiLean.R411
open Finset Real
open Set (Icc)

def spectralSlope (n : ℕ) (x : ℝ) :=
  (∑ i ∈ range n, (sin (ang n (2*i+1)))⁻¹ * x^i) / (1 + x^n)

private theorem pair_sign {n i j : ℕ} (h : i+j+1 = n) {x : ℝ}
    (hx : 0 < x) (hi : x ≤ 1) (cap : (n:ℝ)*x+x^n ≤ n-1) (ij : i ≤ j) :
    0 ≤ ((i:ℝ)*x^i + j*x^j)*(1+x^n) - (x^i+x^j)*(n*x^n) := by
  have H := pow_le_pow_of_le_one hx.le hi ij
  have G : x^n * x^i ≤ x*x^j := by
    rw [← pow_add,← pow_succ']
    exact pow_le_pow_of_le_one hx.le hi (by omega)
  have dn : (n:ℝ)-1 = i+j := by subst n; push_cast; ring
  have step : ((i:ℝ)+j)*x^j ≤ i*x^i + j*x^j := by
    rw [add_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left H (by positivity)) _
  have bound := mul_le_mul_of_nonneg_right cap (pow_nonneg hx.le j)
  rw [dn] at bound
  have extra := mul_le_mul_of_nonneg_right step (pow_nonneg hx.le n)
  have rel := congrArg (fun u : ℝ => u*x^j*x^n) dn
  linarith only [step,extra,bound,rel,mul_le_mul_of_nonneg_left G (Nat.cast_nonneg (α := ℝ) n)]

private theorem pow_der (i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t^i) (i*x^i/x) x := by
  convert (hasDerivAt_id' x).pow i using 1
  cases i with
  | zero => simp
  | succ i =>
    rw [pow_succ]
    simp
    field_simp

private theorem pair_mono {n i j : ℕ} (h : i+j+1 = n) :
    MonotoneOn (fun x : ℝ => (x^i+x^j)/(1+x^n)) (Icc 0 (1-2/(n:ℝ))) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have cont : ContinuousOn (fun x : ℝ => (x^i+x^j)/(1+x^n)) (Icc 0 (1-2/(n:ℝ))) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    have := hx.1
    positivity
  have D {x : ℝ} (hx : 0 < x) :=
    ((pow_der i hx).add (pow_der j hx)).div
      ((hasDerivAt_const x (1:ℝ)).add (pow_der n hx)) (by simp; positivity)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont
  · intro x hx
    rw [interior_Icc] at hx
    exact (D hx.1).differentiableAt.differentiableWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have xp := hx.1
  have hi : x ≤ 1 := by linarith [hx.2,show 0 ≤ 2/(n:ℝ) by positivity]
  have low : 2 / (n:ℝ) ≤ 1-x := by linarith [hx.2]
  have cap : (n:ℝ)*x+x^n ≤ n-1 := by
    linarith only [(div_le_iff₀ np).mp low,pow_le_one₀ xp.le hi (n := n)]
  have der := D xp
  simp only [Pi.add_apply,zero_add] at der
  erw [der.deriv]
  apply div_nonneg _ (sq_nonneg _)
  field_simp
  rcases le_total i j with ij|ji
  · linarith only [pair_sign h xp hi cap ij]
  · linarith only [pair_sign (show j+i+1=n by omega) xp hi cap ji]


private theorem grid_sin {n i : ℕ} (hi : i < n) :
    0 < sin (ang n (2*i+1)) := by
  apply sin_pos_of_pos_of_lt_pi
  · have hn : 0 < n := by omega
    unfold ang
    positivity
  · have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h : ((2*i+1:ℕ):ℝ) < 2*n := by exact_mod_cast (show 2*i+1 < 2*n by omega)
    rw [ang, ← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
    exact mul_lt_mul_of_pos_right h pi_pos

private theorem grid_reverse {n i : ℕ} (hi : i < n) :
    sin (ang n (2*(n-1-i)+1)) = sin (ang n (2*i+1)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : ang n (2*(n-1-i)+1) = π - ang n (2*i+1) := by
    unfold ang
    push_cast [Nat.cast_sub (show i ≤ n-1 by omega),Nat.cast_sub (show 1 ≤ n by omega)]
    field_simp
    ring
  rw [e,sin_pi_sub]

private theorem pair_sum (n : ℕ) (x : ℝ) :
    2 * spectralSlope n x = ∑ i ∈ range n, (sin (ang n (2*i+1)))⁻¹ *
      ((x^i + x^(n-1-i))/(1+x^n)) := by
  unfold spectralSlope
  rw [two_mul]
  conv_lhs => rhs; lhs; rw [← sum_range_reflect]
  rw [← add_div, ← sum_add_distrib, div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [grid_reverse (mem_range.mp hi)]
  ring

theorem spectralSlope_mono (n : ℕ) :
    MonotoneOn (spectralSlope n) (Icc 0 (1-2/(n:ℝ))) := by
  intro x hx y hy le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [pair_sum,pair_sum]
  refine sum_le_sum ?_
  intro i hi
  have h := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (pair_mono (by omega : i+(n-1-i)+1=n) hx hy le)
    (inv_nonneg.mpr (grid_sin h).le)

theorem spectralSlope_zero {n : ℕ} (hn : 0 < n) : 2*(n:ℝ)/π ≤ spectralSlope n 0 := by
  rw [spectralSlope, zero_pow hn.ne', add_zero, div_one, sum_eq_single_of_mem 0 (mem_range.mpr hn)]
  · simp only [mul_zero,zero_add,pow_zero,mul_one]
    rw [← inv_div]
    refine inv_anti₀ (grid_sin (i := 0) hn) ?_
    simpa [ang] using sin_le (show 0 ≤ ang n (2*0+1) by unfold ang; positivity)
  · intro j _ hj
    rw [zero_pow hj, mul_zero]

#print axioms spectralSlope_mono
#print axioms spectralSlope_zero
end KiwiLean.R411
