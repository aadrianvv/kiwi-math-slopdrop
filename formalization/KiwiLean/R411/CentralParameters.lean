import KiwiLean.R411.CentralGrid
import KiwiLean.R411.CentralTheorem

/-! # The hypotheses of (11) in the full range k ≥ 25, r ≥ 4 -/

noncomputable section
namespace KiwiLean.R411.Central
open Set Real Middle NearLarge

variable {n k : ℕ}

def speed (n k : ℕ) := (2*(k:ℝ)+3)*beta n k

theorem scale_pos (hk : k < n) : 0 < scale n k := by
  have hn : (k:ℝ) < n := by exact_mod_cast hk
  unfold scale
  exact div_pos (by nlinarith) (by positivity)

theorem speed_eq (hk : k < n) : speed n k * scale n k = gap n k := by
  rw [speed,beta,mul_assoc,div_mul_cancel₀ _ (scale_pos hk).ne',scale,Nat.cast_add,
    Nat.cast_one,show 2*((k:ℝ)+1)+1 = 2*k+3 by ring,mul_div_cancel₀ _ (by positivity)]
  rfl

theorem grid_weight_sum (hk : k < n) :
    (2*beta n k-((n-k-1:ℕ):ℝ)/scale n k)/(2*(k:ℝ)+1) =
      1-beta n k-1/((n-k:ℕ):ℝ) := by
  have hp := scale_pos hk
  have hr : 0 < n-k := by omega
  have h1 := speed_eq hk
  unfold speed gap at h1
  have h2 : (2*(k:ℝ)+1)*scale n k = (n:ℝ)^2-k^2 := by
    rw [scale,mul_div_cancel₀ _ (by positivity)]
  have he : (n:ℝ) = ((n-k:ℕ):ℝ)+k := by rw [Nat.cast_sub hk.le]; ring
  rw [Nat.cast_sub hr,Nat.cast_one]
  field_simp
  rw [he] at h1 h2
  linear_combination ((n-k:ℕ):ℝ)*h1 - (((n-k:ℕ):ℝ)-1)*h2

theorem beta_min (hk : 25 ≤ k) (hr : 4 ≤ n-k) : 0.72 ≤ beta n k := by
  have hk' : (25:ℝ) ≤ k := by exact_mod_cast hk
  have hn : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have he : (0:ℝ) < (n:ℝ)^2-k^2 := by nlinarith
  have hu : 0.75*((n:ℝ)^2-k^2) ≤ (n:ℝ)^2-((k:ℝ)+1)^2 := by nlinarith
  have hl : 0.72*(2*((k:ℝ)+1)+1) ≤ 0.75*(2*k+1) := by linarith
  rw [beta,le_div_iff₀ (scale_pos (by omega : k < n))]
  unfold scale
  rw [Nat.cast_add,Nat.cast_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hl he.le,
    mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*(k:ℝ)+1)]

theorem H_min (hk : 25 ≤ k) (hr : 4 ≤ n-k) : 6 ≤ H n k := by
  have hn : 0 < n := by omega
  have hkn : k ≤ n := by omega
  by_cases hu : 8 ≤ n-k
  · have hm : (8:ℝ) ≤ ((min k (n-k):ℕ):ℝ) := by
      exact_mod_cast (show 8 ≤ min k (n-k) by omega)
    linarith [H_lower hn hkn]
  have hk' : (25:ℝ) ≤ k := by exact_mod_cast hk
  have he := H_reverse hn (show n-k ≤ n by omega)
  rw [Nat.sub_sub_self hkn] at he
  rw [he]
  have h0 : 0 ≤ ((n-k:ℕ):ℝ)/n := by positivity
  rcases hr.eq_or_lt with h|h
  · rw [← h]
    have hn' : 29 ≤ (n:ℝ) := by exact_mod_cast (show 29 ≤ n by omega)
    have ht : (4:ℝ)/n ≤ 0.14 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    push_cast
    nlinarith
  · have hn' : 30 ≤ (n:ℝ) := by exact_mod_cast (show 30 ≤ n by omega)
    have ht : ((n-k:ℕ):ℝ)/n ≤ 0.24 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [show ((n-k:ℕ):ℝ) ≤ 7 by exact_mod_cast (show n-k ≤ 7 by omega)]
    have hh : (5:ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast h
    exact le_trans (by norm_num : (6:ℝ) ≤ 5*1.28) (mul_le_mul hh (by nlinarith)
      (by norm_num) (by positivity))

theorem time_geometry (hk : 25 ≤ k) (hr : 4 ≤ n-k) :
    0 < time n k ∧ time n k ≤ H n k ∧ time n k ≤ scale n k ∧
    1 ≤ beta n k*time n k ∧ potential k (scale n k) (speed n k) (time n k) = 0 := by
  have hn : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have hp := scale_pos (show k < n by omega)
  have ht : (k:ℝ)*(k+1)/n^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have hu : 0 ≤ (k:ℝ)*(k+1)/n^2 := by positivity
  have he := Real.sq_sqrt (sub_nonneg.mpr ht)
  have hd : 0 ≤ distance n k := by unfold distance; nlinarith
  have hd' : distance n k ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have hw : width (scale n k) (time n k) = scale n k * ((k:ℝ)*(k+1)/n^2) := by
    rw [width,time,mul_div_cancel_left₀ _ hp.ne',mul_assoc]
    congr 1
    unfold distance
    linarith only [he]
  have hh : width (scale n k) (time n k) = H n k * (((k:ℝ)+1)/(2*k+1)) := by
    rw [hw,H,scale]
    field_simp
  have hL : time n k ≤ scale n k := mul_le_of_le_one_right hp.le hd'
  have hT := width_bounds hp ⟨show 0 ≤ time n k from mul_nonneg hp.le hd,hL⟩
  have hH := H_min hk hr
  have hlo : H n k/4 ≤ time n k := by
    have hs : 1/2 ≤ ((k:ℝ)+1)/(2*k+1) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ H n k),hT.2]
  have hhi : time n k ≤ H n k := by
    have hs : ((k:ℝ)+1)/(2*k+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ H n k),hT.1]
  refine ⟨by linarith,hhi,hL,by nlinarith [beta_min hk hr],?_⟩
  rw [potential,hw,←mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne',speed_eq (by omega),gap]
  field_simp
  ring

theorem long_geometry (hk : 25 ≤ k) (hr : 4 ≤ n-k) (hl : 4*H n k < scale n k) :
    ((k:ℝ)+1)^2 ≤ speed n k*H n k := by
  have hn : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have hn' : 0 < (n:ℝ) := by linarith
  have hk' : (25:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 0.875*k ≤ H n k := by
    have hh : H n k = scale n k * (k*(2*k+1)/(n:ℝ)^2) := by
      unfold H scale
      field_simp
    have hp := scale_pos (show k < n by omega)
    rw [hh,←mul_assoc,mul_comm (4:ℝ),mul_assoc] at hl
    have he : 4*(k*(2*k+1)/(n:ℝ)^2) < 1 := (mul_lt_iff_lt_one_right hp).mp hl
    rw [← mul_div_assoc,div_lt_one (by positivity)] at he
    rw [H,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_sub_comm,div_pow,div_le_iff₀ (by positivity)]
    linarith
  have ha : (2*(k:ℝ)+3)*0.72 ≤ speed n k :=
    mul_le_mul_of_nonneg_left (beta_min hk hr) (by positivity)
  have h := mul_le_mul ha hh (by positivity) (by linarith : 0 ≤ speed n k)
  exact le_trans (by nlinarith) h

/-- Equation (11) in the full range of §4, assuming the node product
solves the differentiated Chebyshev equation and (7) holds at t. -/
theorem central_grid {z : Fin (n-k-1) → ℝ} {t Y : ℝ} (hk : 25 ≤ k) (hr : 4 ≤ n-k)
    (hz : ∀ j, 0 < z j) (hz' : ∀ j, z j ≤ 2*scale n k)
    (i : Fin (n-k-1)) (hi : ∀ j, j ≠ i → z i < z j)
    (he : ∀ u, Equation z k (scale n k) (speed n k) u)
    (ht : t ∈ Icc (z i) (scale n k)) (hY : Interpolates z k (scale n k) ((n-k:ℕ):ℝ) t Y) :
    |Y| ≤ bound n k := by
  have hp := scale_pos (show k < n by omega)
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
  have hb : 0 < beta n k := by linarith [beta_min hk hr]
  obtain ⟨hc,hh,hcB,hbc,hpot⟩ := time_geometry hk hr
  have h := central_theorem (show 3 ≤ n-k by omega) hk' hp hb hc hh hbc hcB
    (long_geometry hk hr) hpot.le hz hz' i hi he ht hY
  have eq : time n k / scale n k = distance n k := by rw [time,mul_div_cancel_left₀ _ hp.ne']
  rw [eq,←speed, speed_eq (by omega),grid_weight_sum (by omega)] at h
  exact h

#print axioms central_grid
end KiwiLean.R411.Central
