import KiwiLean.R189.WindingShellCore

/-!
# Scalar scales for Seysen's second matched peel

The first length is only known to be in its actual shell, and the
incoming determinant in [1/2,2]. Neither is replaced by its central
value. The width chosen for the dual projection makes its central
shell radius equal to a/D.
-/

namespace KiwiLean.R189.SecondPeelScales

open WindingOutsideScales WindingShellCore WindingContractionArithmetic

noncomputable section

def secondWidth (h : ℕ) (a D : ℝ) : ℝ :=
  (a / D) * Real.sqrt (2 * Real.pi / ((h : ℝ)-1))

private theorem radius_ratio_bounds {H : ℝ} (h : 3 ≤ H) :
    let R := peelRadius H * Real.sqrt (2 * Real.pi / (H-1))
    1 ≤ R ∧ R ≤ 5/4 := by
  intro R
  have pi2 : (0 : ℝ) < 2*Real.pi := by positivity
  have H0 : 0 ≤ H := by linarith
  have Hm : 0 < H-1 := by linarith
  have rsq : R^2 = H/(H-1) := by
    dsimp [R, peelRadius]
    rw [mul_pow, Real.sq_sqrt (div_nonneg H0 pi2.le),
      Real.sq_sqrt (div_nonneg pi2.le Hm.le)]
    field_simp
  have R0 : 0 ≤ R := by dsimp [R, peelRadius]; positivity
  have sLower : (1 : ℝ) ≤ R^2 := by rw [rsq]; exact (le_div_iff₀ Hm).2 (by linarith)
  have sUpper : R^2 ≤ (5/4 : ℝ)^2 := by
    rw [rsq]
    apply (div_le_iff₀ Hm).2
    nlinarith
  constructor
  · by_contra! contra
    have pos := mul_pos (sub_pos.mpr contra) (show 0 < 1+R by linarith)
    nlinarith
  · by_contra! contra
    have pos := mul_pos (sub_pos.mpr contra) (show 0 < R+5/4 by linarith)
    nlinarith

theorem secondWidth_bounds {h : ℕ} {B a D : ℝ}
    (rank : 3 ≤ h) (B0 : 0 < B) (Dlo : 1/2 ≤ D) (Dhi : D ≤ 2)
    (lo : shellRadius h B / 2 ≤ a) (hi : a ≤ 2 * shellRadius h B) :
    B/4 ≤ secondWidth h a D ∧ secondWidth h a D ≤ 5*B := by
  have hr : (3:ℝ) ≤ (h:ℝ) := by exact_mod_cast rank
  have rootPos : 0 < Real.sqrt (2 * Real.pi / ((h : ℝ)-1)) := by
    apply Real.sqrt_pos.2
    exact div_pos (by positivity) (by linarith)
  have D0 : 0 < D := by linarith
  have g0 : 0 < shellRadius h B := by
    unfold shellRadius peelRadius
    exact mul_pos B0 (Real.sqrt_pos.2 (div_pos (by linarith) (by positivity)))
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) lo
  have ratio := radius_ratio_bounds hr
  have gLower : B ≤ shellRadius h B * Real.sqrt (2 * Real.pi / ((h : ℝ)-1)) := by
    unfold shellRadius
    rw [mul_assoc]
    simpa using mul_le_mul_of_nonneg_left ratio.1 B0.le
  have gUpper : shellRadius h B * Real.sqrt (2 * Real.pi / ((h : ℝ)-1)) ≤ 5*B/4 := by
    unfold shellRadius
    rw [mul_assoc]
    have h := mul_le_mul_of_nonneg_left ratio.2 B0.le
    linarith
  have aaLow : shellRadius h B/4 ≤ a/D := by
    apply (le_div_iff₀ D0).2
    have mul := mul_le_mul_of_nonneg_left Dhi (show 0 ≤ shellRadius h B/4 by positivity)
    linarith
  have aaHigh : a/D ≤ 4*shellRadius h B := by
    apply (div_le_iff₀ D0).2
    have mul := mul_le_mul_of_nonneg_left Dlo (show 0 ≤ 4*shellRadius h B by positivity)
    linarith
  have lower := mul_le_mul_of_nonneg_right aaLow rootPos.le
  have upper := mul_le_mul_of_nonneg_right aaHigh rootPos.le
  unfold secondWidth
  constructor <;> nlinarith

theorem second_input_scales {h : ℕ} {σ B s a D : ℝ} (P : PeelScales h σ B s)
    (nextRank : 8192 ≤ h-1) (power : B=1/σ^7)
    (Dlo : 1/2 ≤ D) (Dhi : D ≤ 2)
    (lo : shellRadius h B/2 ≤ a) (hi : a ≤ 2*shellRadius h B) :
    PeelScales (h-1) s (secondWidth h a D) (s*Real.exp (-(100/((h-1:ℕ):ℝ)))) := by
  have rankReal : 0 < (h:ℝ) := P.rank_real_positive
  have nextReal : 0 < ((h-1:ℕ):ℝ) := by exact_mod_cast (show 0 < h-1 by omega)
  have bounds := secondWidth_bounds (by omega : 3 ≤ h) P.B_positive Dlo Dhi lo hi
  have sigSmall : σ ≤ 1/16 :=
    P.sigmaRank.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by linarith only [P.rank_real_large]))
  have sigSq : σ^2 ≤ 1/256 := by
    have h := pow_le_pow_left₀ P.sigmaPositive.le sigSmall 2
    norm_num at h
    exact h
  have sig0 : 0 < σ := P.sigmaPositive
  have s0 : 0 < s := P.s_positive
  have low : 1/s^5 ≤ B/4 := by
    have monotone := pow_le_pow_left₀ (by positivity : 0 ≤ σ/2) P.sigma_div_two_le_s 5
    calc
      _ ≤ 1/(σ/2)^5 := div_le_div_of_nonneg_left zero_le_one (by positivity) monotone
      _ = 32/σ^5 := by
        field_simp
        ring
      _ ≤ B/4 := by
        rw [power, div_div]
        have sig5 : 0 < σ^5 := pow_pos sig0 _
        have sig7 : 0 < σ^7 := pow_pos sig0 _
        have hprod : σ^7 = σ^5 * σ^2 := by ring
        apply (div_le_div_iff₀ sig5 (by positivity : 0 < σ^7*4)).2
        rw [hprod]
        have prod := mul_le_mul_of_nonneg_left sigSq sig5.le
        nlinarith
  have high : 5*B ≤ 1/s^9 := by
    calc
      _ ≤ 1/σ^9 := by
        rw [power]
        have sig7 : 0 < σ^7 := pow_pos sig0 _
        have sig9 : 0 < σ^9 := pow_pos sig0 _
        have hprod : σ^9 = σ^7 * σ^2 := by ring
        rw [mul_one_div]
        apply (div_le_div_iff₀ sig7 sig9).2
        rw [hprod]
        have prod := mul_le_mul_of_nonneg_left sigSq sig7.le
        nlinarith
      _ ≤ 1/s^9 := div_le_div_of_nonneg_left zero_le_one (pow_pos s0 _)
        (pow_le_pow_left₀ s0.le P.s_le_sigma 9)
  exact ⟨nextRank,s0,P.s_le_sigma.trans (P.sigmaRank.trans
    (div_le_div_of_nonneg_left zero_le_one nextReal (by exact_mod_cast Nat.sub_le h 1))),
    low.trans bounds.1,bounds.2.trans high,rfl⟩


/-- The selected width makes the second central shell exactly a/D. -/
theorem second_shellRadius_eq {h : ℕ} (rank : 3 ≤ h) (a D : ℝ) :
    shellRadius (h-1) (secondWidth h a D) = a/D := by
  have act : (0 : ℝ) < ((h-1:ℕ):ℝ) := by exact_mod_cast (show 0<h-1 by omega)
  have hc : ((h-1:ℕ):ℝ) = (h:ℝ)-1 := by
    simpa using (Nat.cast_sub (R:=ℝ) (show 1 ≤ h by omega))
  have pp : (0:ℝ) < 2*Real.pi := by positivity
  unfold shellRadius secondWidth peelRadius
  rw [← hc, mul_assoc, ← Real.sqrt_mul (show 0 ≤ 2*Real.pi / ((h-1:ℕ):ℝ) by positivity)]
  have eq : (2*Real.pi / ((h-1:ℕ):ℝ)) * (((h-1:ℕ):ℝ) / (2*Real.pi)) = 1 := by
    field_simp
  rw [eq, Real.sqrt_one, mul_one]

/-- The dual determinant a/D is above the required 1/10 threshold. -/
theorem second_covolume_lower {h : ℕ} {σ B s a D : ℝ} (P : PeelScales h σ B s)
    (power : B=1/σ^7) (Dlo : 1/2 ≤ D) (Dhi : D ≤ 2)
    (lo : shellRadius h B/2 ≤ a) : 1/10 ≤ a/D := by
  have sigOne : σ ≤ 1 := by linarith only [P.sigma_half]
  have sigPow : σ^7 ≤ 1 := by
    simpa using pow_le_pow_left₀ P.sigmaPositive.le sigOne 7
  have B1 : 1 ≤ B := by rw [power]; exact (le_div_iff₀ (pow_pos P.sigmaPositive 7)).2 (by simpa using sigPow)
  have Hbig := P.rank_real_large
  have piHi := Real.pi_lt_four
  have pp : (0:ℝ) < 2*Real.pi := by positivity
  have hdiv : 1 ≤ (h:ℝ)/(2*Real.pi) := (le_div_iff₀ pp).2 (by linarith)
  have r1 : 1 ≤ peelRadius (h:ℝ) := by
    unfold peelRadius
    exact (by simpa using Real.sqrt_le_sqrt hdiv)
  have g1 : 1 ≤ shellRadius h B := by
    unfold shellRadius
    have mul := mul_le_mul B1 r1 (by norm_num : (0:ℝ) ≤ 1) P.B_positive.le
    simpa using mul
  apply (le_div_iff₀ (by linarith : 0 < D)).2
  linarith

end

end KiwiLean.R189.SecondPeelScales
