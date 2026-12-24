import KiwiLean.R411.CentralParameters

/-! # The short central interval for the highest derivative orders

For at most 25 remaining derivatives, the Chebyshev scale is close to
the remaining order r. Using it directly in (11) avoids the coarse
central comparison (6).
-/

namespace KiwiLean.R411.Central
open Real NearLarge

variable {K B β D t d H δ : ℝ} {n k r : ℕ}

private theorem short_envelope (hr : 4 ≤ r) (hk : 231 ≤ K) (hrk : (r:ℝ) ≤ K)
    (hB : B ≤ 1.06*r) (hb : 0 ≤ β) (hb' : β ≤ 1) (hδ : δ ≤ 1/K)
    (hd : 0.5 ≤ d) (hD : 300*r ≤ D) (hw : (r:ℝ)/2 ≤ t*(2-d))
    (hl : 0.5*((r:ℝ)-1) ≤ β*t) (hu : β*t ≤ (r:ℝ)-1) :
    envelope r B β K H d t D δ < 0.4 * 0.854^r := by
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0:ℝ) < r := by linarith
  have hr2 : 0 < (r:ℝ)-2 := by linarith
  have hk0 : 0 < K := by linarith
  have hs : 2 ≤ √(r:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have f : √(δ*factor K β t d) ≤ 1.5/√(r:ℝ) := by
    have hf : 0 ≤ factor K β t d := by unfold factor; positivity
    rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt hr0.le,le_div_iff₀ hr0,mul_assoc]
    refine ⟨by positivity,?_⟩
    refine (mul_le_mul hδ (factor_upper (by linarith) hr0 hrk hb' hw)
      (mul_nonneg hf hr0.le) (by positivity)).trans ?_
    field_simp
    norm_num
  have coeff : 1 + min B (4*H) * (1/r + √(δ*factor K β t d)) ≤ 2.7*√(r:ℝ) := by
    have h := mul_le_mul ((min_le_left B (4*H)).trans hB) (add_le_add_right f (1/r))
      (by positivity) (by positivity)
    have he : (r:ℝ)*(1.5/√(r:ℝ)) = 1.5*√(r:ℝ) := by
      rw [←mul_div_assoc,div_eq_iff (by positivity)]
      nlinarith [Real.sq_sqrt hr0.le]
    linarith only [h,he,mul_one_div (r:ℝ) (r:ℝ),div_self hr0.ne',hs]
  have pre : √((2-d)/(d*D)) ≤ 0.1/√(r:ℝ) := by
    have hp : 0 < d*D := mul_pos (by linarith) (by linarith)
    rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt hr0.le,div_le_div_iff₀ hp (by positivity)]
    exact ⟨by positivity,by nlinarith⟩
  have hbase : 0 ≤ 1 - (β*t-1)/((r:ℝ)-2) := by
    rw [sub_nonneg,div_le_iff₀ hr2]
    linarith
  have hbase' : 1 - (β*t-1)/((r:ℝ)-2) ≤ 0.854 := by
    rw [sub_le_comm,le_div_iff₀ hr2]
    linarith
  have en : energy r D β t d ≤ 0.1/√(r:ℝ)*0.854^(r-2) :=
    mul_le_mul pre (pow_le_pow_left₀ hbase hbase' _) (by positivity) (by positivity)
  refine lt_of_le_of_lt (mul_le_mul coeff en (by unfold energy; positivity) (by positivity)) ?_
  rw [←mul_assoc,show 2.7*√(r:ℝ)*(0.1/√(r:ℝ)) = 0.27 by field_simp; ring,
    show (0.854:ℝ)^r = 0.854^2*0.854^(r-2) by rw [←pow_add,Nat.add_sub_of_le (by omega)],
    ←mul_assoc]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

theorem short_rational (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : n-k ≤ 25) :
    bound n k < 0.4 * 0.854^(n-k) := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 231 ≤ (k:ℝ) := by exact_mod_cast (show 231 ≤ k by omega)
  have hlo : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have hhi : (n:ℝ) ≤ k+25 := by exact_mod_cast (show n ≤ k+25 by omega)
  have hp : (0:ℝ) < n := by linarith
  have hs := scale_pos (show k < n by omega)
  have hr : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub (by omega)
  have hB : ((n-k:ℕ):ℝ) ≤ scale n k := by
    rw [scale,hr,le_div_iff₀ (by positivity)]
    nlinarith
  have hb : beta n k ≤ 1 := by
    rw [beta,div_le_one hs,scale,scale,Nat.cast_add,Nat.cast_one]
    exact div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) (by linarith)
  have hd : 0.5 ≤ distance n k := by
    rw [distance,le_sub_comm,Real.sqrt_le_iff]
    refine ⟨by norm_num,?_⟩
    rw [sub_le_comm,le_div_iff₀ (by positivity)]
    nlinarith [show 0.9*(n:ℝ) ≤ k by linarith]
  have hd' : distance n k ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have ht : beta n k * time n k = scale n (k+1) * distance n k := by
    rw [time,beta,←mul_assoc,div_mul_cancel₀ _ hs.ne']
  refine short_envelope hl hk (by rw [hr]; linarith) ?_
    (by linarith [beta_min (by omega : 25 ≤ k) hl]) hb ?_ hd ?_ ?_ ?_ ?_
  · rw [scale,hr,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n-k by linarith)
      (show (0:ℝ) ≤ 1.06*(2*(k:ℝ)+1)-(n+k:ℝ) by linarith)]
  · rw [←grid_weight_sum (by omega : k < n),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ ((n-k-1:ℕ):ℝ)/scale n k by positivity]
  · rw [gap,hr]
    nlinarith [mul_le_mul (show 0.75*((n:ℝ)-k) ≤ n-k-1 by linarith)
      (show (400:ℝ) ≤ n+k+1 by linarith) (by linarith) (by linarith)]
  · have hh : ((n-k:ℕ):ℝ)/2 ≤ time n k := by
      rw [time]
      linarith only [mul_le_mul hB hd (by norm_num) hs.le]
    exact hh.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  · rw [ht,mul_comm (0.5:ℝ)]
    refine mul_le_mul ?_ hd (by norm_num) (scale_pos (by omega : k+1 < n)).le
    rw [scale,hr,Nat.cast_add,Nat.cast_one,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n:ℝ)-k-2)]
  · have hd'' : distance n k ≤ (k:ℝ)/n := by
      have hh := Real.sq_sqrt (show 0 ≤ 1-(k:ℝ)*(k+1)/n^2 by
        rw [sub_nonneg,div_le_one (by positivity)]; nlinarith)
      have hh' : distance n k * (2-distance n k) = (k:ℝ)*(k+1)/n^2 := by
        unfold distance
        linarith only [hh]
      refine le_trans (show distance n k ≤ distance n k * (2-distance n k) by nlinarith) ?_
      rw [hh']
      field_simp
      nlinarith
    rw [ht,hr,scale,Nat.cast_add,Nat.cast_one,
      show (n:ℝ)^2-((k:ℝ)+1)^2 = ((n:ℝ)-k-1)*(n+k+1) by ring,mul_div_assoc,mul_assoc]
    refine mul_le_of_le_one_right (by linarith) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hd'' (by positivity)) ?_
    field_simp
    nlinarith

#print axioms short_rational
end KiwiLean.R411.Central
