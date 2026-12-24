import KiwiLean.P9a.TotalRecurrence

/-! The global thin-case fee is eventually at most 3/2; the polynomial
fee in the other branch is paid only at a halving of dimension. -/
namespace KiwiLean.P9a
open Filter _root_.KiwiLean.P9a.Geometry
open scoped Topology
noncomputable section

private theorem polynomial_le_geometric (C : ℝ) (k : ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ d : ℕ in atTop, C * (d:ℝ)^k ≤ b^d := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hb).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with d hd
  change C * ((d:ℝ)^k/b^d) < 1 at hd
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hd
  exact hd.le

theorem eventual_thin : ∀ᶠ d : ℕ in atTop, thinFee d ≤ 3/2 := by
  filter_upwards [polynomial_le_geometric 289 12 (by norm_num : (1:ℝ) < 3/2),
    eventually_ge_atTop (1:ℕ)] with d h hd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : (16*(d:ℝ)^6+1)^2 ≤ (3/2:ℝ)^d := by
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (show 16*(d:ℝ)^6+1 ≤ 17*(d:ℝ)^6 by linarith [one_le_pow₀ hd' (n := 6)]) 2) ?_
    exact le_trans (le_of_eq (by ring)) h
  have hi := Real.rpow_le_rpow (by positivity) hh
    (show (0:ℝ) ≤ (d:ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by norm_num) (by omega), ← Real.rpow_natCast_mul
    (by positivity), Nat.cast_ofNat, ← div_eq_mul_inv] at hi
  exact hi

private theorem layer_fee {d : ℕ} (hd : 1 ≤ d) :
    Frame.layerCost d ≤ 33*(d:ℝ)^3 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold Frame.layerCost
  linarith [one_le_pow₀ hd' (n := 3)]

private theorem sum_fee {d : ℕ} (hd : 1 ≤ d) :
    1+2/saving d ≤ 17*(d:ℝ)^3 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := pow_le_pow_left₀ (by positivity)
    (show (d:ℝ)+1 ≤ 2*d by linarith) 3
  unfold saving
  rw [div_div_eq_mul_div, div_one]
  nlinarith only [hh, one_le_pow₀ hd' (n := 3)]

theorem eventual_bulk : ∀ᶠ d : ℕ in atTop, bulkFee d ≤ (11/10:ℝ)^d := by
  let C := (17:ℝ)^2 * (3 * Real.exp 1 * (2 * Real.exp 2) * 33 * 64) * 17
  filter_upwards [polynomial_le_geometric C 22 (by norm_num : (1:ℝ) < 11/10),
    eventually_ge_atTop (1:ℕ)] with d h hd
  refine le_trans ?_ h
  unfold bulkFee Frame.scaleCost
  have hl := layer_fee hd
  have hs := sum_fee hd
  have h₁ : 0 ≤ Frame.layerCost d := by unfold Frame.layerCost; positivity
  have h₂ : 0 ≤ 1 + 2/saving d := by unfold saving; positivity
  calc
    _ ≤ widthCost d ^ 2 *
        (3 * Real.exp 1 * (2 * Real.exp 2) * (33*(d:ℝ)^3) * ((d:ℝ)^2/capRadius d)^2) *
        (17*(d:ℝ)^3) := by gcongr
    _ = _ := by
      unfold widthCost capRadius C
      rw [div_div_eq_mul_div, div_one]
      ring

theorem bulk_payment {d m : ℕ} (hm : m ≤ d) (hd : d ≤ 3*(d-m))
    (h : bulkFee d ≤ (11/10:ℝ)^d) :
    (3/2:ℝ)^m * bulkFee d ≤ (3/2:ℝ)^d := by
  have hh : bulkFee d ≤ (3/2:ℝ)^(d-m) := by
    refine h.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 11/10) hd).trans ?_)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (3/2:ℝ)^m)).trans_eq
    (by rw [← pow_add, Nat.add_sub_of_le hm])

#print axioms eventual_thin
#print axioms eventual_bulk
end
end KiwiLean.P9a
