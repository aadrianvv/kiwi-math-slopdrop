import KiwiLean.S0696.Order

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

lemma s0696_padded_density_real {D n : ℕ} (hD : 8 ≤ D)
    (hn0 : s0696N D ≤ n) (hn1 : n < s0696N (D + 1)) :
    (n : ℝ) ^ 2 * Real.exp (-(8 * (1 + Real.log 3) + 16) *
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) ≤
    (s0696N D : ℝ) ^ 2 * Real.exp (-(1 + Real.log 3) * (D : ℝ)) := by
  have hDreal : (8 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let c : ℝ := 1 + Real.log 3
  let L : ℝ := Real.log (s0696N D : ℝ)
  let R : ℝ := Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))
  let Q : ℝ := 81 * (D : ℝ) ^ 2
  change (n : ℝ) ^ 2 * Real.exp (-(8 * c + 16) * R) ≤
    (s0696N D : ℝ) ^ 2 * Real.exp (-c * (D : ℝ))
  have hNsquare : n < (s0696N D) ^ 2 := by
    calc
      n < s0696N (D + 1) := hn1
      _ ≤ 9 * D * s0696N D := s0696N_ratio D (by omega)
      _ ≤ s0696N D * s0696N D :=
        Nat.mul_le_mul_right _ (nine_mul_le_s0696N D (by omega))
      _ = (s0696N D) ^ 2 := by ring
  have hexp2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
  have h16 : (16 : ℝ) ≤ (s0696N D : ℝ) := by
    exact_mod_cast sixteen_le_s0696N D (by omega)
  have hL2 : 2 ≤ L := by
    dsimp [L]
    rw [← Real.log_exp 2]
    apply (Real.log_lt_log (Real.exp_pos 2) ?_).le
    exact hexp2.trans_le (by linarith : (9 : ℝ) ≤ (s0696N D : ℝ))
  have hLpos : 0 < L := by linarith
  have hN0nat : 0 < s0696N D := by dsimp [s0696N]; positivity
  have hN0pos : (0 : ℝ) < (s0696N D : ℝ) := by exact_mod_cast hN0nat
  have hn0real : (s0696N D : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
  have hlogn_lower : L ≤ Real.log (n : ℝ) := by
    dsimp [L]
    exact Real.log_le_log hN0pos hn0real
  have hNsquareReal : (n : ℝ) < (((s0696N D) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hNsquare
  have hnpos : (0 : ℝ) < (n : ℝ) := hN0pos.trans_le hn0real
  have hlogn_upper : Real.log (n : ℝ) ≤ 2 * L := by
    calc
      Real.log (n : ℝ) ≤ Real.log (((s0696N D) ^ 2 : ℕ) : ℝ) :=
        Real.log_le_log hnpos hNsquareReal.le
      _ = 2 * L := by
        push_cast
        rw [Real.log_pow]
        norm_num [L]
  have hLL : 2 * L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL2) hLpos.le]
  have hlogn_sq : Real.log (n : ℝ) ≤ L ^ 2 := hlogn_upper.trans hLL
  have hloglog_upper : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.log L := by
    calc
      Real.log (Real.log (n : ℝ)) ≤ Real.log (L ^ 2) :=
        Real.log_le_log (hLpos.trans_le hlogn_lower) hlogn_sq
      _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
  have hlogLpos : 0 < Real.log L := Real.log_pos (by linarith)
  have hloglog_lower : Real.log L ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hLpos hlogn_lower
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    hlogLpos.trans_le hloglog_lower
  have hRlower : L / (2 * Real.log L) ≤ R := by
    dsimp [R]
    exact div_le_div₀ (hLpos.trans_le hlogn_lower).le hlogn_lower hloglog_pos hloglog_upper
  have hparam := s0696_parameter_log_bound D hD
  rw [card_s0696Graph_eq_s0696N D (by omega)] at hparam
  dsimp at hparam
  change (D : ℝ) * Real.log L ≤ 4 * L at hparam
  have hD4 : (D : ℝ) ≤ 4 * (L / Real.log L) := by
    rw [show 4 * (L / Real.log L) = 4 * L / Real.log L by ring]
    apply (le_div_iff₀ hlogLpos).mpr
    exact hparam
  have hD8 : (D : ℝ) ≤ 8 * R := by
    rw [show 4 * (L / Real.log L) = 8 * (L / (2 * Real.log L)) by ring] at hD4
    exact hD4.trans (mul_le_mul_of_nonneg_left hRlower (by norm_num))
  have hRpos : 0 < R := by linarith
  have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  have hlog81 : Real.log 81 ≤ (D : ℝ) := by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlogQ : Real.log Q ≤ 2 * (D : ℝ) := by
    dsimp [Q]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    have hlogD := s0696_log_le_half D (by omega)
    linarith
  have hcpos : 0 ≤ c := by
    dsimp [c]
    have h := Real.log_pos (by norm_num : (1 : ℝ) < 3)
    linarith
  have hcd : c * (D : ℝ) ≤ 8 * c * R := by
    have h := mul_le_mul_of_nonneg_left hD8 hcpos
    convert h using 1
    ring
  have hC : c * (D : ℝ) + Real.log Q ≤ (8 * c + 16) * R := by
    linarith
  have hQpos : 0 < Q := by dsimp [Q]; positivity
  have hexpdiv : Real.exp (-(8 * c + 16) * R) ≤ Real.exp (-c * (D : ℝ)) / Q := by
    calc
      Real.exp (-(8 * c + 16) * R) ≤ Real.exp (-c * (D : ℝ) - Real.log Q) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-c * (D : ℝ)) / Q := by rw [Real.exp_sub, Real.exp_log hQpos]
  have hexpQ : Real.exp (-(8 * c + 16) * R) * Q ≤ Real.exp (-c * (D : ℝ)) := by
    calc
      Real.exp (-(8 * c + 16) * R) * Q ≤ (Real.exp (-c * (D : ℝ)) / Q) * Q :=
        mul_le_mul_of_nonneg_right hexpdiv hQpos.le
      _ = Real.exp (-c * (D : ℝ)) := by field_simp [hQpos.ne']
  have hNle : n ≤ 9 * D * s0696N D := hn1.le.trans (s0696N_ratio D (by omega))
  have hNreal : (n : ℝ) ≤ 9 * (D : ℝ) * (s0696N D : ℝ) := by exact_mod_cast hNle
  have hNfactor : (n : ℝ) ^ 2 ≤ Q * (s0696N D : ℝ) ^ 2 := by
    dsimp [Q]
    calc
      (n : ℝ) ^ 2 ≤ (9 * (D : ℝ) * (s0696N D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hNreal 2
      _ = 81 * (D : ℝ) ^ 2 * (s0696N D : ℝ) ^ 2 := by ring
  calc
    (n : ℝ) ^ 2 * Real.exp (-(8 * c + 16) * R) ≤
        Q * (s0696N D : ℝ) ^ 2 * Real.exp (-(8 * c + 16) * R) := by gcongr
    _ = (s0696N D : ℝ) ^ 2 * (Real.exp (-(8 * c + 16) * R) * Q) := by ring
    _ ≤ (s0696N D : ℝ) ^ 2 * Real.exp (-c * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hexpQ (by positivity)

end

end KiwiLean.S0696
