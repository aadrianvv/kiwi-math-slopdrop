import KiwiLean.P5d.HighParameters
import KiwiLean.P5d.HighScale

/-! Squeeze the exponent using the two independent high-dimensional
price estimates. The displayed constants are not optimized. -/
namespace KiwiLean.P5d.High
open Filter Real
open scoped Topology
noncomputable section

variable {d m b p : ℕ} {g : ℝ}

private theorem lower_cost (hd : 2 ≤ d) (hm : m = scale d)
    (hl : 1/((d:ℝ)+20+4*logb 2 d) ≤ g) :
    1 - (d:ℝ)*g ≤ 220 * ((m:ℝ) / d) := by
  obtain ⟨hk,hu,hk',_⟩ := clog_bounds hd
  have hp : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hz : 0 ≤ logb 2 d :=
    logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast (show 1 ≤ d by omega))
  have hi : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hj : (Nat.clog 2 d:ℝ) ≤ m := by exact_mod_cast (show Nat.clog 2 d ≤ m by omega)
  calc
    _ ≤ 1 - (d:ℝ)*(1/((d:ℝ)+20+4*logb 2 d)) :=
      sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hl hp.le)
    _ = (20 + 4*logb 2 d)/((d:ℝ)+20+4*logb 2 d) := by
      have hh : 0 < (d:ℝ)+20+4*logb 2 d := by positivity
      field_simp
      ring
    _ ≤ (220*(m:ℝ))/d := div_le_div₀ (by positivity) (by linarith) hp (by linarith)
    _ = _ := mul_div_assoc _ _ _

private theorem upper_log (hm : 0 < m) (hp : 0 < p)
    (hu : g ≤ logb 2 (3*((2^b:ℕ):ℝ)) / ((p:ℝ)*logb 2 ((2^m:ℕ):ℝ))) :
    g ≤ ((b:ℝ)+2) / ((p:ℝ)*m) := by
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num : (0:ℝ) < 3)
    (by norm_num : (3:ℝ) ≤ 2^2)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hl
  push_cast at hu hl
  rw [logb_mul (by norm_num) (by positivity),logb_pow,logb_pow,
    logb_self_eq_one (by norm_num),mul_one,mul_one] at hu
  exact hu.trans (div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity))

private theorem upper_cost (hd : 2 ≤ d) (hm : m = scale d) (hb : b = padding d + m)
    (hp : p = d-(4*b+3)) (hs : 256*m ≤ d)
    (hu : g ≤ ((b:ℝ)+2) / ((p:ℝ)*m)) :
    (d:ℝ)*g - 1 ≤ 220 * ((m:ℝ) / d) := by
  obtain ⟨hk,hk',_,_⟩ := clog_bounds hd
  have hz : 0 < m := hm.symm ▸ scale_pos d
  unfold padding at hb
  have h₁ : 4*(b:ℝ)+3 ≤ 87*(m:ℝ) := by
    exact_mod_cast (show 4*b+3 ≤ 87*m by omega)
  have h₂ : (b:ℝ)+2 ≤ (m:ℝ) + 22*Nat.clog 2 d := by
    exact_mod_cast (show b+2 ≤ m+22*Nat.clog 2 d by omega)
  have h₃ : (d:ℝ) = p + (4*(b:ℝ)+3) := by
    exact_mod_cast (show d = p + (4*b+3) by omega)
  have h₄ : (d:ℝ) * Nat.clog 2 d ≤ (m:ℝ)^2 := by
    exact_mod_cast (show d * Nat.clog 2 d ≤ m^2 by rw [hm]; exact scale_product d)
  have h₅ : (d:ℝ) ≤ 2*p := by exact_mod_cast (show d ≤ 2*p by omega)
  have h₆ : (d:ℝ)*((b:ℝ)+2) ≤ (p:ℝ)*m + 109*(m:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d),congrArg (fun x : ℝ ↦ x*m) h₃,h₄]
  have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast hz
  calc
    _ ≤ (d:ℝ)*(((b:ℝ)+2) / ((p:ℝ)*m)) - 1 :=
      sub_le_sub (mul_le_mul_of_nonneg_left hu dp.le) le_rfl
    _ ≤ 109*(m:ℝ)/p := by
      field_simp
      linarith only [h₆]
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ pp dp]
      linarith only [mul_le_mul_of_nonneg_right h₅ mp.le,mul_nonneg pp.le mp.le]

theorem price_squeeze (hd : 2 ≤ d) (hs : 256 * scale d ≤ d)
    (hl : 1/((d:ℝ)+20+4*logb 2 d) ≤ g)
    (hu : ∀ (A B L D p : ℕ) (a β : ℝ), Admissible d A B L D p a β →
      g ≤ logb 2 (3*(B:ℝ)) / ((p:ℝ)*logb 2 D)) :
    |(d:ℝ)*g - 1| ≤ 660 * √(logb 2 d / d) := by
  let m := scale d
  let b := padding d + m
  have hmp := scale_pos d
  have hb : 8*b+64 ≤ d := by
    have hh := (clog_bounds hd).2.1
    unfold b padding m
    omega
  have h := admissible_parameters hd hmp (show b = padding d + m from rfl) hb
  have hp := upper_log hmp h.moment (hu _ _ _ _ _ _ _ h)
  have hw := upper_cost hd rfl (show b = padding d + scale d from rfl) rfl hs hp
  have hx := lower_cost hd rfl hl
  have hy := scale_ratio hd
  exact abs_le.mpr ⟨by linarith only [hx,hy],by linarith only [hw,hy]⟩

#print axioms price_squeeze
end
end KiwiLean.P5d.High
