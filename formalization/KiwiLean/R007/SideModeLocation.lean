import KiwiLean.R007.PositiveScale
import KiwiLean.R007.HistogramLaws
/-! The exact mode of the real Boltzmann side lies within one of M log 2. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open Real
private theorem ratio_sq (q:Tilt)(d:ℕ):(q:ℝ)^(2*d+1)=((q:ℝ)^d)^2*(q:ℝ) := by
  rw [two_mul,pow_succ,pow_add,pow_two]
theorem ratio_low_after_half (q:Tilt)(d:ℕ)(h:(q:ℝ)^d≤1/2):sideRatio q d≤1 := by
  let a:ℝ:=(q:ℝ)^d
  have P:0<a := pow_pos q.property.1 _
  have qa:a*(q:ℝ)≤a := mul_le_of_le_one_right P.le q.property.2.le
  have H:a≤1/2:=h
  have low:0<1-a*(q:ℝ):=by linarith
  rw [sideRatio,ratio_sq,pow_succ]
  apply (div_le_one (sq_pos_of_pos low)).mpr
  change a^2*(q:ℝ) ≤ (1-a*(q:ℝ))^2
  exact (mul_le_of_le_one_right (sq_nonneg _) q.property.2.le).trans (by nlinarith)
theorem ratio_high_before_half (q:Tilt)(d:ℕ)(h:(1/2:ℝ)≤(q:ℝ)^(d+1)):1<sideRatio q d := by
  let a:ℝ:=(q:ℝ)^d
  have P:0<a := pow_pos q.property.1 _
  have Q:0<(q:ℝ) := q.property.1
  have L:(q:ℝ)<1:=q.property.2
  rw [pow_succ] at h
  change 1/2≤a*(q:ℝ) at h
  have low:0<1-a*(q:ℝ):=sub_pos.mpr (pow_lt_one₀ Q.le L (Nat.succ_ne_zero d))
  rw [sideRatio,ratio_sq,pow_succ]
  apply (one_lt_div (sq_pos_of_pos low)).mpr
  change (1-a*(q:ℝ))^2 < a^2*(q:ℝ)
  have ss:(a*(q:ℝ))^2<a^2*(q:ℝ):=by
    have := mul_pos (mul_pos (sq_pos_of_pos P) Q) (sub_pos.mpr L)
    nlinarith
  exact lt_of_le_of_lt (by nlinarith) ss
theorem mode_half_bracket (q:Tilt):
    (q:ℝ)^(sideMode q+1)<1/2 ∧ (sideMode q=0 ∨ 1/2<(q:ℝ)^(sideMode q-1)) := by
  constructor
  · by_contra! h
    exact (not_lt_of_ge (mode_ratio q)) (ratio_high_before_half q _ h)
  · by_cases e:sideMode q=0
    · exact Or.inl e
    · right
      by_contra! h
      exact (not_lt_of_ge (ratio_low_after_half q _ h)) (before_mode q (by omega))
theorem expTilt_pow (M:ℝ)(hM:0<M)(k:ℕ):((expTilt M hM:ℝ)^k)=Real.exp (-(k:ℝ)/M) := by
  change Real.exp (-1/M)^k=_
  rw [←Real.exp_nat_mul]; congr 1; ring
theorem durfee_mode_location (M:ℝ)(hM:0<M):|((sideMode (expTilt M hM):ℕ):ℝ)-M*Real.log 2| < 1 := by
  let q:=expTilt M hM
  let m:=sideMode q
  obtain ⟨A,B⟩:=mode_half_bracket q
  have half:1/2=Real.exp (-Real.log 2):=by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  rw [half] at A B
  change ((expTilt M hM:ℝ)^(m+1))<_ at A
  rw [expTilt_pow] at A
  have A':=Real.exp_lt_exp.mp A
  push_cast at A'
  have A'': -((m:ℝ)+1)< -Real.log 2*M:=(div_lt_iff₀ hM).mp A'
  have low:(m:ℝ)-1<M*Real.log 2:=by
    rcases B with E|B
    · change m=0 at E; rw [E]; have hpos:=mul_pos hM (Real.log_pos (by norm_num:(1:ℝ)<2)); norm_num; linarith
    · change Real.exp _ < ((expTilt M hM:ℝ)^(m-1)) at B
      rw [expTilt_pow] at B
      have U:=(lt_div_iff₀ hM).mp (Real.exp_lt_exp.mp B)
      by_cases mm:m=0
      · rw [mm]; have hpos:=mul_pos hM (Real.log_pos (by norm_num:(1:ℝ)<2)); norm_num; linarith
      · rw [Nat.cast_sub (by omega),Nat.cast_one] at U
        nlinarith
  change |(m:ℝ)-M*Real.log 2|<1
  rw [abs_lt]
  constructor <;> nlinarith
#print axioms mode_half_bracket
#print axioms durfee_mode_location
end KiwiLean.R007