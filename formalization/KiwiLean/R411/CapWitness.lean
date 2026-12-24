import KiwiLean.R411.PolynomialCap

/-! # Two polynomial witnesses for a cap below the Chebyshev value

The larger of the degree n−1 jet and the scaled degree n jet supplies a
uniform target. It is also an upper bound on the relative Lipschitz cap.
-/
noncomputable section
namespace KiwiLean.R411
open Polynomial Polynomial.Chebyshev Set
open Spline (sigma D eval_iterated_deriv chebyshev_endpoint)

variable {n k : ℕ} {τ : ℝ}

def capRatio (n k : ℕ) (τ : ℝ) := max (D (n-1) k / D n k) (τ / sigma n)

theorem prev_floor (hn : 100 ≤ n) (hk : k < n) :
    0.49*((n-k:ℕ):ℝ)/n ≤ D (n-1) k / D n k := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) < n := by exact_mod_cast hk
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  rw [prev_ratio (by omega) hk, Nat.cast_sub hk.le]
  field_simp
  linarith

theorem capRatio_pos (hn : 100 ≤ n) (hk : k < n) (τ : ℝ) :
    0 < capRatio n k τ := by
  have hr : 0 < n-k := by omega
  exact lt_of_lt_of_le (by positivity) ((prev_floor hn hk).trans (le_max_left _ _))

theorem capRatio_bound (n k : ℕ) (τ : ℝ) :
    τ ≤ capRatio n k τ * sigma n := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  exact (div_le_iff₀ hs).mp (le_max_right _ _)

theorem scaled_chebyshev (hn : 0 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    JetClass n τ (-1) 1 (fun t => (τ/sigma n)*(T ℝ n).eval t) := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  have ha := div_nonneg hl hs.le
  refine ⟨contDiff_const.mul (Alternation.smooth_eval _ _),?_,?_⟩
  · intro t ht
    dsimp only
    rw [abs_mul,abs_of_nonneg ha]
    refine (mul_le_of_le_one_right ha ?_).trans ((div_le_one hs).mpr hu)
    conv => lhs; rw [←Real.cos_arccos ht.1 ht.2,T_real_cos]
    exact Real.abs_cos_le_one _
  intro t _ s _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,←mul_sub,eval_iterated_deriv]
  dsimp only
  suffices (derivative^[n-1] (T ℝ n)).eval t - (derivative^[n-1] (T ℝ n)).eval s =
      sigma n * (t-s) by
    rw [this,←mul_assoc,div_mul_cancel₀ _ hs.ne',abs_mul,abs_of_nonneg hl]
  rcases lt_trichotomy t s with h|rfl|h
  · rw [←neg_sub s t, mul_neg,←Alternation.top_slope hn h,neg_sub]
  · ring
  exact Alternation.top_slope hn h

theorem cap_witness (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      capRatio n k τ ≤ |iteratedDeriv k G 1| / D n k := by
  have hn : 0 < n := by omega
  have hd : 0 < D n k := by unfold D; positivity
  unfold capRatio
  rcases le_total (τ/sigma n) (D (n-1) k / D n k) with h|h
  · refine ⟨_,polynomial_cap (by omega) hl,?_⟩
    rw [max_eq_left h,chebyshev_endpoint (by omega : 0 < n-1) (by omega : k ≤ n-1)]
    exact div_le_div_of_nonneg_right (le_abs_self _) hd.le
  refine ⟨_,scaled_chebyshev hn hl hu,?_⟩
  rw [max_eq_right h,iteratedDeriv_const_mul_field,chebyshev_endpoint hn (by omega : k ≤ n),
    le_div_iff₀ hd]
  exact le_abs_self _

#print axioms cap_witness
end KiwiLean.R411
