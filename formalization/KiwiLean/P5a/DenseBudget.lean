module

public import KiwiLean.P5a.DenseScan
public import KiwiLean.P5a.PolicyCodeSigned

/-! Scale the comparison from a single encoded scan to the full root.
The number of labels is Nq and the mass spacing is a multiple of w/q. -/
@[expose] public section
namespace KiwiLean.P5a.DenseScan
open Finset Real

variable {P : ℕ → ℕ → ℝ} {a b : ℕ → ℕ} {n N q : ℕ} {s w H ρ : ℝ}

theorem log_cost (hρ : 1 ≤ ρ) : 1 + log (2 + ρ) ≤ 5 * log (2*ρ) := by
  have hp := zero_lt_one.trans_le hρ
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at he
  have hi := log_le_log (by positivity : 0 < 2 + ρ) (show 2 + ρ ≤ 2*(2*ρ) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hi
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ 2*ρ by linarith)]

theorem Valid.records_cost (v : Valid P s a b (N*q) n)
    (hF : OrderedBound P (N*q) n (H*ρ)) (hρ : 1 ≤ ρ) (hH : H = N*w)
    (hs : w ≤ q*s) :
    ((code (records P s a b (N*q))).length : ℝ) ≤
      40 * N * q * log (2*ρ) := by
  have hp := zero_lt_one.trans_le hρ
  have hbudget : H*ρ/s ≤ ((N*q:ℕ):ℝ)*ρ := by
    rw [div_le_iff₀ v.pos,hH,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)) hp.le).trans_eq (by ring)
  refine (v.code_length_of_budget hF hp.le hbudget).trans ?_
  have h₁ := log_le_log (by positivity : 0 < 2 + ρ/2) (show 2 + ρ/2 ≤ 2 + ρ by linarith)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left
    ((add_le_add_right h₁ 1).trans (log_cost hρ)) (by positivity : 0 ≤ 8*((N:ℝ)*q))).trans_eq
      (by ring)

theorem radius {V U A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hρ : 1 ≤ ρ) (hw : 0 ≤ w) (hH : H = N*w) (hv : 0 ≤ V)
    (hv' : V ≤ A*w*H*ρ) (hu : U ≤ D*N*q*log (2*ρ)) (hu' : 0 ≤ U) :
    56 * (√(V*U) + 4*w*U) ≤
      56 * (√(A*D)+4*D) * H * (√(q*ρ*log (2*ρ)) + q*log (2*ρ)) := by
  have hp := zero_lt_one.trans_le hρ
  have hl := log_nonneg (by linarith : 1 ≤ 2*ρ)
  have hh : 0 ≤ H := by rw [hH]; positivity
  have he := mul_le_mul hv' hu hu' (hv.trans hv')
  rw [show A*w*H*ρ * (D*N*q*log (2*ρ)) = A*D * H^2 * (q*ρ*log (2*ρ)) by
    rw [hH]; ring] at he
  have ha := sqrt_le_sqrt he
  rw [sqrt_mul (by positivity : 0 ≤ A*D*H^2), sqrt_mul (by positivity : 0 ≤ A*D), sqrt_sq hh] at ha
  have hb : 4*w*U ≤ 4*D*H*(q*log (2*ρ)) := by
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*w)).trans_eq (by rw [hH]; ring)
  linarith only [ha,hb,
    show 0 ≤ √(A*D)*H*(q*log (2*ρ)) by positivity,
    show 0 ≤ D*H*√(q*ρ*log (2*ρ)) by positivity]

end KiwiLean.P5a.DenseScan
