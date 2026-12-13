module

public import KiwiLean.P16a.PoolSparse
public import KiwiLean.P16a.PrimesGrowth

/-! Logarithmic estimates for prime pools when the arity may grow. -/

@[expose] public section
namespace KiwiLean.P16a
open Real
open scoped Nat.Prime

/-- The elementary prime estimate loses at most twice the logarithm of
the ambient log scale, uniformly in the choice of the smaller cutoff. -/
theorem log_pool_supply {x J : ℝ} (h₁ : log 8 ≤ x) (h₂ : log x ≤ J)
    (h₃ : -log (log 2 / 4) ≤ J) :
    0 < π ⌊exp x⌋₊ ∧ x - 2*J ≤ log (π ⌊exp x⌋₊) := by
  have hx : 0 < x := (log_pos (by norm_num : (1:ℝ) < 8)).trans_le h₁
  have hc : 0 < log 2 / 4 := div_pos (log_pos (by norm_num)) (by norm_num)
  have he := primeCounting_mul_log_lower ((log_le_iff_le_exp (by norm_num)).mp h₁)
  rw [log_exp] at he
  have hp : (0:ℝ) < π ⌊exp x⌋₊ :=
    pos_of_mul_pos_left ((mul_pos (exp_pos x) hc).trans_le he) hx.le
  have hl := log_le_log (mul_pos (exp_pos x) hc) he
  rw [log_mul (exp_pos x).ne' hc.ne', log_exp, log_mul hp.ne' hx.ne'] at hl
  exact ⟨Nat.cast_pos.mp hp, by linarith only [hl,h₂,h₃]⟩

private theorem pool_le_choose {r N m : ℕ} (hr : 0 < r) (hrN : 2*r ≤ N)
    (h : (2*r)^r * m ≤ N^r) : m ≤ N.choose r := by
  refine Nat.le_of_mul_le_mul_left (le_trans ?_ (b := N^r) ?_)
    (by positivity : 0 < 2^r * r.factorial)
  · rw [mul_pow] at h
    exact (Nat.mul_le_mul_right m (Nat.mul_le_mul_left _ (Nat.factorial_le_pow r))).trans h
  calc
    _ ≤ (2 * (N + 1 - r))^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^r * N.descFactorial r := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-- At the optimizing arity, the logarithmic margin simultaneously ensures
enough distinct subsets and the first moment bound for sparsity. -/
theorem pool_log_bounds {r N m R : ℕ} {d x J T : ℝ} (hr : 3 ≤ r)
    (hN : 0 < N) (hm : 0 < m) (hR : 0 < R)
    (hJ : log 32 ≤ J) (hx : 50*J ≤ x) (hd : 100*J ≤ d)
    (hbudget : T + ((r:ℝ)-2)*d = ((r:ℝ)-1)*x)
    (hlr : log r ≤ J) (hlN : x-2*J ≤ log N)
    (hlm : log m ≤ T+J) (hlR : log R ≤ d-100*J) :
    r ≤ N ∧ m ≤ N.choose r ∧ 32*m*R^(r-2) ≤ N^(r-1) := by
  have hr' : 3 ≤ (r:ℝ) := by exact_mod_cast hr
  have hr₀ : 0 < (r:ℝ) := by linarith
  have hr₁ : 0 ≤ (r:ℝ)-1 := by linarith
  have hr₂ : 0 ≤ (r:ℝ)-2 := by linarith
  have hJ' : 0 ≤ J := (log_nonneg (by norm_num : (1:ℝ) ≤ 32)).trans hJ
  have hrJ := mul_le_mul_of_nonneg_right hr' hJ'
  have hN' : (0:ℝ) < N := by positivity
  have hl₂ : log (2*(r:ℝ)) ≤ 2*J := by
    rw [log_mul (by norm_num) hr₀.ne']
    linarith only [hlr, (log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 32)).trans hJ]
  have hrN : 2*r ≤ N := by
    have hh := (log_le_log_iff (by positivity : (0:ℝ) < 2*r) hN').mp
      (hl₂.trans (by linarith only [hx,hJ',hlN]))
    exact_mod_cast hh
  refine ⟨by omega, pool_le_choose (by omega) hrN ?_, ?_⟩
  · have hh : (2*(r:ℝ))^r * m ≤ (N:ℝ)^r := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow]
      linarith only [hbudget, hlm, mul_le_mul_of_nonneg_left hlN hr₀.le,
        mul_le_mul_of_nonneg_left hl₂ hr₀.le, mul_le_mul_of_nonneg_left hd hr₂, hx, hrJ, hJ']
    exact_mod_cast hh
  have hh : 32*(m:ℝ)*(R:ℝ)^(r-2) ≤ (N:ℝ)^(r-1) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_ofNat]
    linarith only [hbudget, hlm, mul_le_mul_of_nonneg_left hlN hr₁,
      mul_le_mul_of_nonneg_left hlR hr₂, hrJ, hJ', hJ]
  exact_mod_cast hh

end KiwiLean.P16a
