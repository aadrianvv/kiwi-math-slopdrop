import KiwiLean.R404.TriangularVolumeMomentScale

/-! # The truncated volume moment with an arm bound only through the base scale

At radii beyond S, monotonicity clips the one-arm estimate at S. The exact
m+1-power from the anchored graph sum cancels the adverse M/S factor, retaining
precisely quadratic growth per integrated vertex in the outer box size M.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KiwiLean.R404.Triangular

theorem integral_truncatedVolume_pow_le_clipped_graph {M S m : ℕ}
    (hS : 0 < S) (hSM : S ≤ M) (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ S →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        K * (L : ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (M : ℝ) ω ^ m ∂siteLaw p) ≤
      (volumeArmConstant K / (S : ℝ)^armExponent)^(m+1) *
        ((m : ℝ)^(m+1) * (72*(M : ℝ)^2)^m) := by
  let a := armExponent
  let z : ℝ := ((M : ℝ)/S)^a
  let K' : ℝ := K*z
  have ha : 0 ≤ a := by norm_num [a, armExponent]
  have hM : 0 < M := hS.trans_le hSM
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hSMr : (S:ℝ) ≤ M := by exact_mod_cast hSM
  have hz : 1 ≤ z := Real.one_le_rpow ((le_div_iff₀ hSr).2 (by simpa using hSMr)) ha
  have hz0 : 0 ≤ z := zero_le_one.trans hz
  have hK' : 0 ≤ K' := mul_nonneg hK hz0
  have wall (L : ℕ) (hL : 0 < L) (hLM : L ≤ M/2) :
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        K' * (L : ℝ)^(-a) := by
    by_cases hLS : L ≤ S
    · exact (hArm L hL hLS).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hK hz) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
      have hSL : S ≤ L := (lt_of_not_ge hLS).le
      have hL' : (L:ℝ) ≤ M := by exact_mod_cast (hLM.trans (Nat.div_le_self M 2))
      have hmono : (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
          (siteLaw p).real {ω | (S : ℝ≥0∞) ≤ clusterRadius ω} := by
        apply measureReal_mono _ (measure_ne_top _ _)
        intro ω hω
        exact (by exact_mod_cast hSL : (S : ℝ≥0∞) ≤ L).trans hω
      calc
        _ ≤ K*(S:ℝ)^(-a) := hmono.trans (hArm S hS le_rfl)
        _ = K*((L:ℝ)/S)^a * (L:ℝ)^(-a) := by
          rw [Real.div_rpow hLr.le hSr.le, Real.rpow_neg hSr.le, Real.rpow_neg hLr.le]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos hLr a)]
        _ ≤ K'*(L:ℝ)^(-a) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right hL' hSr.le) ha) hK)
            (Real.rpow_nonneg hLr.le _)
  have hc : volumeArmConstant K' ≤ volumeArmConstant K*z := by
    unfold volumeArmConstant
    have H : max K' 1 ≤ max K 1*z := by
      apply max_le
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hz0
      · exact hz.trans (le_mul_of_one_le_left hz0 (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (by norm_num) _)).trans_eq (by ring)
  have hden : 0 < (M:ℝ)^a := Real.rpow_pos_of_pos hMr _
  have hquot : volumeArmConstant K' / (M:ℝ)^a ≤ volumeArmConstant K / (S:ℝ)^a := by
    calc
      _ ≤ volumeArmConstant K*z / (M:ℝ)^a := div_le_div_of_nonneg_right hc hden.le
      _ = _ := by
        dsimp [z]
        rw [Real.div_rpow hMr.le hSr.le]
        field_simp [hden.ne', ne_of_gt (Real.rpow_pos_of_pos hSr a)]
  have hp := integral_truncatedVolume_pow_le_graph_bound hM hm p hK' wall
  rw [← div_pow] at hp
  refine hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ hquot _) (by positivity))
  exact div_nonneg ((volumeArmConstant_ge_one K').trans' zero_le_one) hden.le

/-- The order-(12) bound at an arbitrary outer scale J times the reference
scale T, with no one-arm premise outside T. -/
theorem integral_truncatedVolume_pow_le_clipped_scale {T J : ℝ}
    (hT : 1 ≤ T) (hJ : 1 ≤ J) {m : ℕ} (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ T →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤
        K * (L : ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (J*T) ω ^ m ∂siteLaw p) ≤
      ((volumeArmConstant K * (2:ℝ)^armExponent)^(m+1) *
        (m:ℝ)^(m+1) * 72^m) * J^(2*m) *
        T^(volumeExponent*(m:ℝ)-armExponent) := by
  let S := ⌊T⌋₊
  let M := ⌊J*T⌋₊
  let a := armExponent
  let A := volumeArmConstant K
  have ha : 0 ≤ a := by norm_num [a, armExponent]
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hTS : (S:ℝ) ≤ T := Nat.floor_le hT0.le
  have hT1 : T < (S:ℝ)+1 := Nat.lt_floor_add_one _
  have hJT : T ≤ J*T := le_mul_of_one_le_left hT0.le hJ
  have hSM : S ≤ M := Nat.floor_mono hJT
  have hMs : (M:ℝ) ≤ J*T := Nat.floor_le (by positivity)
  have hS : 0 < S := by
    exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.cast_zero, zero_add] at hT1; linarith)
  have hSr : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hS0 : 0 < (S:ℝ) := zero_lt_one.trans_le hSr
  have hHalf : T/2 ≤ (S:ℝ) := by linarith only [hT1,hSr]
  have hA : 0 ≤ A := (volumeArmConstant_ge_one K).trans' zero_le_one
  have he : latticeBox (J*T) = latticeBox (M:ℝ) :=
    latticeBox_eq_latticeBox_natFloor (by positivity)
  have hvol : ∀ ω, truncatedVolume (J*T) ω = truncatedVolume (M:ℝ) ω := by
    intro ω
    unfold truncatedVolume
    rw [he]
  simp_rw [hvol]
  have raw := integral_truncatedVolume_pow_le_clipped_graph hS hSM hm p hK
    (fun L hL hLS => hArm L hL ((by exact_mod_cast hLS : (L:ℝ) ≤ S).trans hTS))
  have hs : A / (S:ℝ)^a ≤ A * (2:ℝ)^a * T^(-a) := by
    calc
      _ ≤ A/(T/2)^a :=
        div_le_div_of_nonneg_left hA (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hHalf ha)
      _ = _ := by
        rw [Real.div_rpow hT0.le (by norm_num : (0:ℝ)≤2), Real.rpow_neg hT0.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hT0 a),
          ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) a)]
  have hm' : (72*(M:ℝ)^2)^m ≤ (72*(J*T)^2)^m := by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hMs 2) (by norm_num)
  refine raw.trans ((mul_le_mul (pow_le_pow_left₀ (by positivity) hs _)
    (mul_le_mul_of_nonneg_left hm' (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  rw [mul_pow (A*(2:ℝ)^a), mul_pow (72:ℝ), mul_pow J, mul_pow (J^2) (T^2), ← pow_mul, ← pow_mul,
    ← Real.rpow_natCast (T^(-a)), ← Real.rpow_mul hT0.le,
    ← Real.rpow_natCast T (2*m)]
  have hE : (-a)*(↑(m+1):ℝ) + (↑(2*m):ℝ) =
      volumeExponent*(m:ℝ)-armExponent := by
    push_cast
    norm_num [a, volumeExponent, armExponent]
    ring
  rw [← hE, Real.rpow_add hT0]
  ring

#print axioms integral_truncatedVolume_pow_le_clipped_graph
#print axioms integral_truncatedVolume_pow_le_clipped_scale

end KiwiLean.R404.Triangular
