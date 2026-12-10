module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact rational comparisons that turn the tail coefficient estimates into negativity. -/

@[expose] public section
namespace KiwiLean.Audit1_1

private noncomputable def quarterRoot (x : ℝ) : ℝ := x ^ (1/4 : ℝ)

private theorem quarterRoot_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ quarterRoot x :=
  Real.rpow_nonneg hx _

private theorem quarterRoot_pow {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    x ^ ((q : ℝ)/4) = (quarterRoot x)^q := by
  rw [quarterRoot, ← Real.rpow_mul_natCast hx]
  congr 1
  ring

private theorem rpow_3_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ)/4) = (quarterRoot x)^3 := by
  simpa only [Nat.cast_ofNat] using quarterRoot_pow hx 3

private theorem rpow_5_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((5 : ℝ)/4) = (quarterRoot x)^5 := by
  simpa only [Nat.cast_ofNat] using quarterRoot_pow hx 5

private theorem rpow_7_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((7 : ℝ)/4) = (quarterRoot x)^7 := by
  simpa only [Nat.cast_ofNat] using quarterRoot_pow hx 7

private theorem rpow_9_quarters {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((9 : ℝ)/4) = (quarterRoot x)^9 := by
  simpa only [Nat.cast_ofNat] using quarterRoot_pow hx 9

private theorem quarterRoot_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (quarterRoot x)^4 = x := by
  rw [← quarterRoot_pow hx 4]
  norm_num

private theorem quarterRoot_le_mul {x m c : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : x ≤ c^4*m) : quarterRoot x ≤ c*quarterRoot m := by
  by_contra! ht
  have he := pow_lt_pow_left₀ ht (mul_nonneg hc (quarterRoot_nonneg hm)) (by decide : 4 ≠ 0)
  rw [mul_pow, quarterRoot_pow_four hx, quarterRoot_pow_four hm] at he
  exact (not_lt_of_ge h) he

private theorem mul_le_quarterRoot {x m c : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (h : c^4*m ≤ x) : c*quarterRoot m ≤ quarterRoot x := by
  by_contra! ht
  have he := pow_lt_pow_left₀ ht (quarterRoot_nonneg hx) (by decide : 4 ≠ 0)
  rw [mul_pow, quarterRoot_pow_four hx, quarterRoot_pow_four hm] at he
  exact (not_lt_of_ge h) he

private theorem tail_quarter_roots {m r : ℝ} (hm : 10000 ≤ m) (hlo : 95/100*m < r) (hhi : r ≤ m) :
    (987/1000)*quarterRoot m ≤ quarterRoot (r+1/4) ∧
    quarterRoot (r+1/4) ≤ (1001/1000)*quarterRoot m ∧
    quarterRoot (2*m+r+1/4) ≤ (1317/1000)*quarterRoot m := by
  have hm0 : 0 ≤ m := by linarith
  have hr0 : 0 ≤ r + 1/4 := by linarith
  have hn0 : 0 ≤ 2*m+r+1/4 := by linarith
  refine ⟨mul_le_quarterRoot hr0 hm0 ?_,
    quarterRoot_le_mul hr0 hm0 (by norm_num) ?_,
    quarterRoot_le_mul hn0 hm0 (by norm_num) ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      (show (987/1000 : ℝ)^4 ≤ 95/100 by norm_num) hm0
    linarith
  · refine (show r+1/4 ≤ (1001/1000)*m by linarith).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) hm0
  · refine (show 2*m+r+1/4 ≤ (3001/1000)*m by linarith).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) hm0

/-- The three tail coefficient bounds combine with exactly the majorant in the source. -/
theorem tail_coefficients_le_majorant {m r f0 f1 f2 : ℝ}
    (hm : 10000 ≤ m) (hlo : 95/100*m < r) (hhi : r ≤ m)
    (h0 : f0 ≤ 6*(4*m+r))
    (h1 : f1 ≤ (2/10)*(2*m+r+1/4)^((5:ℝ)/4) +
      (225/100)*(2*m+r+1/4)^((3:ℝ)/4) + (75/10)*(2*m+r))
    (h2 : f2 ≤ -(43/10000)*(r+1/4)^((9:ℝ)/4) + (8/100)*(r+1/4)^((7:ℝ)/4) +
       (4/10)*(r+1/4)^((5:ℝ)/4) + (41/10)*(r+1/4)^((3:ℝ)/4) + 8*r) :
    f0+f1+f2 ≤ -(38/10000)*m^((9:ℝ)/4) + (81/1000)*m^((7:ℝ)/4) +
       (120/100)*m^((5:ℝ)/4) + 10*m^((3:ℝ)/4) + 61*m := by
  let x := quarterRoot m
  let u := quarterRoot (r+1/4)
  let v := quarterRoot (2*m+r+1/4)
  have hm0 : 0 ≤ m := by linarith
  have hr0 : 0 ≤ r+1/4 := by linarith
  have hnr0 : 0 ≤ 2*m+r+1/4 := by linarith
  obtain ⟨hu₁, hu₂, hv⟩ := tail_quarter_roots hm hlo hhi
  change (987/1000)*x ≤ u at hu₁
  change u ≤ (1001/1000)*x at hu₂
  change v ≤ (1317/1000)*x at hv
  have hx : 0 ≤ x := quarterRoot_nonneg hm0
  have hu : 0 ≤ u := quarterRoot_nonneg hr0
  have hv0 : 0 ≤ v := quarterRoot_nonneg hnr0
  have hpowLow (q : ℕ) : (987/1000)^q*x^q ≤ u^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hu₁ q
  have hpowU (q : ℕ) : u^q ≤ (1001/1000)^q*x^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu hu₂ q
  have hpowV (q : ℕ) : v^q ≤ (1317/1000)^q*x^q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hv0 hv q
  have h9 : (38/10000)*x^9 ≤ (43/10000)*u^9 := by
    nlinarith only [hpowLow 9, pow_nonneg hx 9]
  have h7 : (8/100)*u^7 ≤ (81/1000)*x^7 := by
    nlinarith only [hpowU 7, pow_nonneg hx 7]
  have h5 : (4/10)*u^5+(2/10)*v^5 ≤ (120/100)*x^5 := by
    nlinarith only [hpowU 5, hpowV 5, pow_nonneg hx 5]
  have h3 : (41/10)*u^3+(225/100)*v^3 ≤ 10*x^3 := by
    nlinarith only [hpowU 3, hpowV 3, pow_nonneg hx 3]
  rw [rpow_5_quarters hnr0, rpow_3_quarters hnr0] at h1
  rw [rpow_9_quarters hr0, rpow_7_quarters hr0, rpow_5_quarters hr0,
    rpow_3_quarters hr0] at h2
  rw [rpow_9_quarters hm0, rpow_7_quarters hm0, rpow_5_quarters hm0, rpow_3_quarters hm0]
  change f1 ≤ (2/10)*v^5+(225/100)*v^3+(75/10)*(2*m+r) at h1
  change f2 ≤ -(43/10000)*u^9+(8/100)*u^7+(4/10)*u^5+(41/10)*u^3+8*r at h2
  change f0+f1+f2 ≤ -(38/10000)*x^9+(81/1000)*x^7+(120/100)*x^5+10*x^3+61*m
  linarith only [h0, h1, h2, h9, h7, h5, h3, hhi, hm0]

/-- After division by the ninth power of the fourth root, every positive term is
bounded by its value at `m = 10000`. -/
theorem tail_majorant_neg {m : ℝ} (hm : 10000 ≤ m) :
    -(38/10000)*m^((9:ℝ)/4) + (81/1000)*m^((7:ℝ)/4) +
      (120/100)*m^((5:ℝ)/4) + 10*m^((3:ℝ)/4) + 61*m < 0 := by
  let x := quarterRoot m
  have hm0 : 0 ≤ m := by linarith
  have hx0 : 0 ≤ x := quarterRoot_nonneg hm0
  have hx4 : x^4 = m := quarterRoot_pow_four hm0
  have hx : 10 ≤ x := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hx0 (by decide : 4 ≠ 0)
    rw [hx4] at hh
    norm_num at hh
    linarith
  have hweight (q s : ℕ) (he : q+s=9) : (10:ℝ)^s*x^q ≤ x^9 := by
    calc
      _ ≤ x^s*x^q := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hx s) (pow_nonneg hx0 q)
      _ = _ := by rw [← pow_add, Nat.add_comm s q, he]
  have h7 := hweight 7 2 rfl
  have h5 := hweight 5 4 rfl
  have h4 := hweight 4 5 rfl
  have h3 := hweight 3 6 rfl
  have hpos : 0 < x^9 := pow_pos (by linarith) _
  rw [rpow_9_quarters hm0, rpow_7_quarters hm0, rpow_5_quarters hm0, rpow_3_quarters hm0]
  change -(38/10000)*x^9+(81/1000)*x^7+(120/100)*x^5+10*x^3+61*m < 0
  rw [← hx4]
  linarith only [h7,h5,h4,h3,hpos]

/-- The three estimates imply a strictly negative coefficient at the chosen tail index. -/
theorem tail_coefficients_negative {m r f0 f1 f2 : ℝ}
    (hm : 10000 ≤ m) (hlo : 95/100*m < r) (hhi : r ≤ m)
    (h0 : f0 ≤ 6*(4*m+r))
    (h1 : f1 ≤ (2/10)*(2*m+r+1/4)^((5:ℝ)/4) +
      (225/100)*(2*m+r+1/4)^((3:ℝ)/4) + (75/10)*(2*m+r))
    (h2 : f2 ≤ -(43/10000)*(r+1/4)^((9:ℝ)/4) + (8/100)*(r+1/4)^((7:ℝ)/4) +
      (4/10)*(r+1/4)^((5:ℝ)/4) + (41/10)*(r+1/4)^((3:ℝ)/4) + 8*r) :
    f0+f1+f2 < 0 :=
  (tail_coefficients_le_majorant hm hlo hhi h0 h1 h2).trans_lt (tail_majorant_neg hm)

#print axioms tail_coefficients_le_majorant
#print axioms tail_majorant_neg
#print axioms tail_coefficients_negative

end KiwiLean.Audit1_1
