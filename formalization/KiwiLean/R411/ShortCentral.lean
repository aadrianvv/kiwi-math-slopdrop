import KiwiLean.R411.ShortGeometry

/-! # The short central interval at every complementary order from 4 to 25 -/
namespace KiwiLean.R411.Short
open NearLarge Central Real
open Spline (D)

variable {n k : ℕ}

theorem factor_estimate (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    √((1-beta n k-1/((n-k:ℕ):ℝ))*factor k (beta n k) (time n k) (distance n k)) ≤ 0.32 := by
  obtain ⟨hl',_,_,hb,hδ⟩ := scale_bounds hn hl hu
  obtain ⟨hd,hd',_⟩ := geometry hn hl hu
  have hk : (75:ℝ) ≤ k := by exact_mod_cast (show 75 ≤ k by omega)
  have hk0 : 0 < k := by omega
  have hb' : 0.72 ≤ beta n k := beta_min (by omega) hl
  have ht : 1.2 ≤ time n k := by
    rw [time]
    nlinarith [show (4:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast hl]
  have hw : 1.2 ≤ time n k * (2-distance n k) := by nlinarith
  have hf : factor k (beta n k) (time n k) (distance n k) ≤ 0.1024*k := by
    have h1 : (2*(k:ℝ)+3)*beta n k/(2*k+1) ≤ 1.1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : √((2*(k:ℝ)+3)*beta n k/(time n k*(2-distance n k))) ≤ 0.16*k := by
      rw [Real.sqrt_le_iff,div_le_iff₀ (by linarith)]
      exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left hw (sq_nonneg (k:ℝ))]⟩
    unfold factor
    linarith
  rw [Real.sqrt_le_iff]
  have hβ : 0 ≤ beta n k := by linarith
  refine ⟨by norm_num,(mul_le_mul hδ hf (by unfold factor; positivity) (by positivity)).trans ?_⟩
  field_simp
  norm_num

theorem cost_bound (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    (Central.bound n k)^2 ≤ cost (n-k)/(n:ℝ)^(n-k-1) := by
  let r : ℝ := ((n-k:ℕ):ℝ)
  let d := distance n k
  let f := factor k (beta n k) (time n k) d
  let x := 1-(beta n k*time n k-1)/(r-2)
  let δ := 1-beta n k-1/r
  let B := min (scale n k) (4*Middle.H n k)
  have hn0 : 0 < n := by omega
  have hr : 4 ≤ r := by unfold r; exact_mod_cast hl
  have hr' : r ≤ 25 := by unfold r; exact_mod_cast hu
  have hr0 : 0 < r := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) (geometry hn hl hu).1
  have hg : 0 < gap n k := lt_of_lt_of_le (by have : 0 < n-k := (by omega); positivity)
    (geometry hn hl hu).2.2.2.1
  have hD : 0 ≤ (2-d)/(d*gap n k) := div_nonneg
    (by unfold d; linarith [(geometry hn hl hu).2.1]) (by positivity)
  have hB : 0 ≤ B := le_min (scale_pos (show k < n by omega)).le
    (by linarith [H_min (by omega : 25 ≤ k) hl])
  have hB' : B ≤ 1.16*r := by
    refine le_trans ((min_le_left _ _).trans (scale_bounds hn hl hu).2.1) ?_
    change (1+(r-1)/151)*r ≤ _
    exact mul_le_mul_of_nonneg_right (by linarith) hr0.le
  have he : 1+B*(1/r+√(δ*f)) ≤ 1+1.16*(1+0.32*r) := by
    have hh : √(δ*f) ≤ 0.32 := factor_estimate hn hl hu
    have h := mul_le_mul hB' (add_le_add_right hh (1/r)) (by positivity) (by positivity)
    linarith only [h,mul_one_div r r,div_self hr0.ne']
  change ((1+B*(1/r+√(δ*f))) * (√((2-d)/(d*gap n k)) * x^(n-k-2)))^2 ≤ _
  rw [mul_pow,mul_pow,Real.sq_sqrt hD,pow_right_comm]
  have hpre : (2-d)/(d*gap n k) ≤ pre (n-k)/(r*n) := pre_bound hn hl hu
  have hx : x^2 ≤ ((r-1)/(r-2))^2*(2*r-1)/n := mass_bound hn hl hu
  have hp := hD.trans hpre
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) he 2)
    (mul_le_mul hpre (pow_le_pow_left₀ (sq_nonneg x) hx (n-k-2)) (by positivity) hp)
      (by positivity) (by positivity)) ?_
  rw [div_pow,show n-k-1 = n-k-2+1 by omega,pow_succ]
  unfold cost r
  exact le_of_eq (by ring)

theorem central_cost (hn : 100 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    Central.bound n k ≤ 0.39*0.84^(n-k) := by
  have hn0 : 0 < n := by omega
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  refine (cost_bound hn hl hu).trans ((div_le_iff₀ (by positivity)).mpr
    ((center_cost hl hu).trans ?_))
  gcongr
  exact_mod_cast hn

theorem central_prev (hn : 100 ≤ n) (hl : 5 ≤ n-k) (hu : n-k ≤ 25) :
    Central.bound n k ≤ D (n-1) k / D n k := by
  have hn0 : 0 < n := by omega
  refine le_trans ?_ (prev_floor hn (by omega : k < n))
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  refine (cost_bound hn (by omega) hu).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [div_pow,show n-k-1=n-k-3+2 by omega,pow_add,mul_comm ((n:ℝ)^(n-k-3)),
    ←mul_assoc,div_mul_cancel₀ _ (by positivity)]
  refine (center_prev hl hu).trans ?_
  gcongr
  exact_mod_cast hn

#print axioms central_prev
#print axioms central_cost
end KiwiLean.R411.Short
