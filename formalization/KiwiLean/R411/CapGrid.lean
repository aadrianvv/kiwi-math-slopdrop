import KiwiLean.R411.CapComparisons
import KiwiLean.R411.CapEnvelope

/-! # The polynomial comparison throughout the central interval -/
namespace KiwiLean.R411.Central
open NearLarge Real
open Spline (D)

variable {n k : ℕ}

theorem short_geometry (hn : 256 ≤ n) (hl : 4 ≤ n-k)
    (hu : ((n-k:ℕ):ℝ) ≤ 0.1*n) :
    0.55 ≤ distance n k ∧ distance n k ≤ 1 ∧
    (1-distance n k)^2 ≤ 2*((n-k:ℕ):ℝ)/n ∧
    1.4*n*((n-k:ℕ):ℝ) ≤ gap n k ∧
    (n-k = 4 → 0.82 ≤ distance n k ∧ 1.47*n*((n-k:ℕ):ℝ) ≤ gap n k) := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hlo : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  rw [Nat.cast_sub (by omega : k ≤ n)] at hu ⊢
  have hs : (1-distance n k)^2 ≤ 2*((n:ℝ)-k)/n := by
    rw [distance,sub_sub_cancel,Real.sq_sqrt,sub_le_comm]
    · field_simp
      nlinarith [sq_nonneg ((n:ℝ)-k)]
    · rw [sub_nonneg,div_le_one (by positivity)]
      nlinarith
  have hd : distance n k ≤ 1 := sub_le_self _ (Real.sqrt_nonneg _)
  have he : (1-distance n k)^2*n ≤ 2*((n:ℝ)-k) := (le_div_iff₀ hp).mp hs
  have h2 : (1-distance n k)^2 ≤ 0.2 := hs.trans ((div_le_iff₀ hp).mpr (by linarith))
  refine ⟨by nlinarith,hd,hs,?_,?_⟩
  · rw [gap]
    nlinarith [mul_le_mul (show 0.75*((n:ℝ)-k) ≤ n-k-1 by linarith)
      (show 1.9*(n:ℝ) ≤ n+k+1 by linarith) (by linarith) (by linarith)]
  intro h
  have h' : (n:ℝ) = k+4 := by exact_mod_cast (show n=k+4 by omega)
  rw [gap]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (1-distance n k))],
    by rw [h']; nlinarith⟩

theorem short_cap (hn : 256 ≤ n) (hl : 4 ≤ n-k) (hu : ((n-k:ℕ):ℝ) ≤ 0.1*n) :
    bound n k ≤ 0.49*((n-k:ℕ):ℝ)/n := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlo : (k:ℝ)+4 ≤ n := by exact_mod_cast (show k+4 ≤ n by omega)
  have hp : (0:ℝ) < n := by linarith
  have hs := scale_pos (show k < n by omega)
  have hr : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub (by omega)
  obtain ⟨hd,hd',h1,hD,h4⟩ := short_geometry hn hl hu
  have hk : 230 ≤ (k:ℝ) := by linarith
  have hB : ((n-k:ℕ):ℝ) ≤ scale n k := by
    rw [scale,hr,le_div_iff₀ (by positivity)]
    nlinarith
  have hb : beta n k ≤ 1 := by
    rw [beta,div_le_one hs,scale,scale,Nat.cast_add,Nat.cast_one]
    exact div_le_div₀ (by nlinarith) (by nlinarith) (by positivity) (by linarith)
  have ht : beta n k * time n k = scale n (k+1) * distance n k := by
    rw [time,beta,←mul_assoc,div_mul_cancel₀ _ hs.ne']
  refine envelope_cap hn' hl hu hk (by linarith) ?_
    (div_nonneg (scale_pos (by omega : k+1 < n)).le hs.le) hb ?_ ?_ hD hd hd' h4 h1 ?_ ?_
  · rw [scale,hr,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n-k by linarith)
      (show (0:ℝ) ≤ 1.06*(2*(k:ℝ)+1)-(n+k:ℝ) by linarith)]
  · rw [←grid_weight_sum (by omega : k < n),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ ((n-k-1:ℕ):ℝ)/scale n k by positivity]
  · have hh : ((n-k:ℕ):ℝ)/2 ≤ time n k := by
      rw [time]
      linarith only [mul_le_mul hB hd (by norm_num) hs.le,Nat.cast_nonneg (α := ℝ) (n-k)]
    exact hh.trans (le_mul_of_one_le_right (by linarith) (by linarith))
  · rw [ht]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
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

theorem bound_prev (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    bound n k ≤ D (n-1) k / D n k := by
  rcases le_total (0.1*(n:ℝ)) ((n-k:ℕ):ℝ) with h|h
  · exact central_cap_long hk hr range h
  have hn : 256 ≤ n := by
    rcases range with h'|h'
    · exact h'
    have h'' : (256:ℝ) ≤ n := by
      linarith [show (50:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast h'.2]
    exact_mod_cast h''
  exact (short_cap hn hr h).trans (prev_floor (by omega) (by omega))

#print axioms bound_prev
end KiwiLean.R411.Central
