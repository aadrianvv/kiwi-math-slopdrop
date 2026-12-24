import KiwiLean.R411.MiddleOrders

/-! # The envelope in (11) and the two simplifications in (13)

All bounds here use the real parameters directly. The grid-specific
inequalities for the Chebyshev parameters are proved separately.
-/
noncomputable section
namespace KiwiLean.R411.Central
open Real

variable {B β K H d t D δ : ℝ} {r : ℕ}

def factor (K β t d : ℝ) :=
  (2*K+3)*β/(2*K+1) + 1/2*√((2*K+3)*β/(t*(2-d)))

def energy (r : ℕ) (D β t d : ℝ) :=
  √((2-d)/(d*D)) * (1-(β*t-1)/((r:ℝ)-2))^(r-2)

def envelope (r : ℕ) (B β K H d t D δ : ℝ) :=
  (1 + min B (4*H) * (1/r + √(δ*factor K β t d))) * energy r D β t d

theorem factor_from26 (hk : 26 ≤ K) (hp : 0 < H) (hu : H ≤ K)
    (hb' : β ≤ 1) (ht : H/2 ≤ t*(2-d)) :
    factor K β t d * H ≤ 2.25*K := by
  have hk' : 0 < K := by linarith
  have ht' : 0 < t*(2-d) := by linarith
  have h1 : (2*K+3)*β/(2*K+1) ≤ 1.1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : √((2*K+3)*β/(t*(2-d))) ≤ 2.2*K/H := by
    rw [Real.sqrt_le_iff,div_pow,div_le_div_iff₀ ht' (by positivity)]
    refine ⟨by positivity,?_⟩
    have hh : (2*K+3)*β*H ≤ 2.2*K^2 := by
      exact (mul_le_mul (show (2*K+3)*β ≤ 2.2*K by nlinarith) hu hp.le
        (by positivity)).trans_eq (by ring)
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,
      mul_le_mul_of_nonneg_left ht (sq_nonneg K),mul_nonneg (sq_nonneg K) hp.le]
  rw [le_div_iff₀ hp] at h2
  unfold factor
  linarith only [mul_le_mul_of_nonneg_right h1 hp.le, h2,hu,hk]

theorem factor_upper (hk : 38 ≤ K) (hp : 0 < H) (hu : H ≤ K)
    (hb' : β ≤ 1) (ht : H/2 ≤ t*(2-d)) :
    factor K β t d * H ≤ 2.25*K :=
  factor_from26 (by linarith) hp hu hb' ht

theorem sqrt_delta_from26 (hk : 26 ≤ K) (hp : 0 < H) (hu : H ≤ K)
    (hb : 0.92 ≤ β) (hb' : β ≤ 1) (ht : H/2 ≤ t*(2-d)) (hδ : δ ≤ 1/K) :
    √(δ * factor K β t d) ≤ 1.5/√H := by
  have hk' : 0 < K := by linarith
  have hb0 : 0 < β := by linarith
  have hf : 0 ≤ factor K β t d := by unfold factor; positivity
  rw [Real.sqrt_le_iff,div_pow,Real.sq_sqrt hp.le,le_div_iff₀ hp]
  refine ⟨by positivity,?_⟩
  have hh := factor_from26 hk hp hu hb' ht
  rw [mul_assoc]
  refine (mul_le_mul hδ hh (mul_nonneg hf hp.le) (by positivity)).trans ?_
  field_simp
  norm_num

theorem sqrt_delta_upper (hk : 38 ≤ K) (hp : 0 < H) (hu : H ≤ K)
    (hb : 0.92 ≤ β) (hb' : β ≤ 1) (ht : H/2 ≤ t*(2-d)) (hδ : δ ≤ 1/K) :
    √(δ * factor K β t d) ≤ 1.5/√H :=
  sqrt_delta_from26 (by linarith) hp hu hb hb' ht hδ

theorem energy_exp (hr : 26 ≤ r) (ht : β*t ≤ (r:ℝ)-1) :
    energy r D β t d ≤ √((2-d)/(d*D))*Real.exp (1-β*t) := by
  have hr' : 0 < (r:ℝ)-2 := by linarith [show (26:ℝ) ≤ r by exact_mod_cast hr]
  have hs : 0 ≤ 1 - (β*t-1)/((r:ℝ)-2) := by
    rw [sub_nonneg,div_le_iff₀ hr']
    linarith
  unfold energy
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := Real.add_one_le_exp ((1-β*t)/((r:ℝ)-2))
  refine (pow_le_pow_left₀ hs (le_trans (le_of_eq ?_) he) (r-2)).trans_eq ?_
  · ring
  · rw [← Real.exp_nat_mul,Nat.cast_sub (by omega : 2 ≤ r),Nat.cast_ofNat,
      mul_div_cancel₀ _ hr'.ne']

theorem prefactor_upper (hk : 0 < K) (hp : 0 < H) (hd : 0 ≤ d)
    (hdD : 0.475*K*H ≤ d*D) :
    √((2-d)/(d*D)) ≤ 2.1/(√K * √H) := by
  have h : 0 < d*D := lt_of_lt_of_le (by positivity) hdD
  rw [Real.sqrt_le_iff,div_pow,mul_pow,Real.sq_sqrt hk.le,Real.sq_sqrt hp.le,
    div_le_div_iff₀ h (by positivity)]
  exact ⟨by positivity,by linarith only [hdD,mul_nonneg hd (mul_pos hk hp).le,(mul_pos hk hp).le]⟩

theorem envelope_flexible {A : ℝ} (hk : 26 ≤ K) (hp : 23 ≤ H) (hu : H ≤ K)
    (hr : 26 ≤ r) (hr' : H ≤ 2*r) (hb : 0.92 ≤ β) (hb' : β ≤ 1)
    (ht : H/2 ≤ t*(2-d)) (hδ : δ ≤ 1/K) (hv : β*t ≤ (r:ℝ)-1)
    (hd : 0 ≤ d) (hdD : 0.475*K*H ≤ d*D) (ht' : H/4 ≤ t)
    (hA : 2.1*(9+6*√H) ≤ A*√H) :
    envelope r B β K H d t D δ ≤ A / √K * Real.exp (1-0.23*H) := by
  have hk0 : 0 < K := by linarith
  have hp0 : 0 < H := by linarith
  have hr0 : 0 < (r:ℝ) := by linarith
  have hr2 : 0 < (r:ℝ)-2 := by linarith [show (26:ℝ) ≤ r by exact_mod_cast hr]
  have hs : 0 ≤ 1 - (β*t-1)/((r:ℝ)-2) := by
    rw [sub_nonneg,div_le_iff₀ hr2]
    linarith
  have henergy : 0 ≤ energy r D β t d := by unfold energy; positivity
  have h1 : 1 + min B (4*H) * (1/r + √(δ*factor K β t d)) ≤ 9+6*√H := by
    have hh := sqrt_delta_from26 hk hp0 hu hb hb' ht hδ
    have hu1 : H*(1/r) ≤ 2 := by rw [← mul_div_assoc,div_le_iff₀ hr0]; linarith
    have hu2 : H*(1.5/√H) = 1.5*√H := by
      rw [← mul_div_assoc,div_eq_iff (by positivity)]
      nlinarith [Real.sq_sqrt hp0.le]
    linarith only [mul_le_mul (min_le_right B (4*H)) (add_le_add_right hh (1/r))
      (by positivity) (by positivity),hu1,hu2]
  have h2 : energy r D β t d ≤ 2.1/(√K*√H)*Real.exp (1-0.23*H) := by
    refine le_trans (energy_exp hr hv) (mul_le_mul (prefactor_upper hk0 hp0 hd hdD)
      (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity))
    nlinarith
  refine le_trans (mul_le_mul h1 h2 henergy (by positivity)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  field_simp
  linarith

theorem envelope_upper (hk : 38 ≤ K) (hp : 36 ≤ H) (hu : H ≤ K)
    (hr : 26 ≤ r) (hr' : H ≤ 2*r) (hb : 0.92 ≤ β) (hb' : β ≤ 1)
    (ht : H/2 ≤ t*(2-d)) (hδ : δ ≤ 1/K) (hv : β*t ≤ (r:ℝ)-1)
    (hd : 0 ≤ d) (hdD : 0.475*K*H ≤ d*D) (ht' : H/4 ≤ t) :
    envelope r B β K H d t D δ ≤ 16 / √K * Real.exp (1-0.23*H) := by
  refine envelope_flexible (by linarith) (by linarith) hu hr hr' hb hb' ht hδ hv hd hdD ht' ?_
  have he : 6 ≤ √H := Real.le_sqrt_of_sq_le (by linarith)
  linarith

#print axioms sqrt_delta_upper
#print axioms energy_exp
#print axioms envelope_upper

end KiwiLean.R411.Central
