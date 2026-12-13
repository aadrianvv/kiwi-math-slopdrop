import KiwiLean.P5d.GapCertificate
import KiwiLean.P5d.GapScore

/-! A polynomial-loss supply of certificates suffices. Evaluate on
square scale indices, so the extra factor 4k of internal subdivisions
costs at most 2√k+2 dyadic levels, with no rounding of real logarithms. -/
namespace KiwiLean.P5d
open MeasureTheory Filter Real
noncomputable section

variable {d m k K : ℕ} {B : ProbabilityMeasure (WalkPath d)} {V c : ℝ}

def GridGain (B : ProbabilityMeasure (WalkPath d)) (V : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∃ (m K : ℕ) (u : ℝ), m+1 = 2^k ∧ 0 < K ∧ 0 < u ∧
    2*V ≤ ((m:ℝ)+1)*u^2 ∧
    1/16 + ((m:ℝ)+1)*(3/4:ℝ)^(4*k) < gapSurplus B m K u ∧
    a B k ≤ 33*(k:ℝ)^14*K

theorem grid_gain_log (hk : 0 < k) (hK : 0 < K)
    (h : a B k ≤ 33*(k:ℝ)^14*K) :
    gamma B * k ≤ logb 2 ((1/16:ℝ)*K/2) + logb 2 116160 + 15*logb 2 k := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hx : 0 < a B k := zero_lt_one.trans_le (a_ge_one B k)
  have he : inflated (a B) k ≤ (1/16:ℝ)*K/2 * 116160 * (k:ℝ)^15 := by
    calc
      _ ≤ 55 * (33*(k:ℝ)^14*K) * (2*k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) (by linarith)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hu : gamma B * k ≤ logb 2 (inflated (a B) k) :=
    (le_div_iff₀ hp).mp (rateInf_le (a_ge_one B) hk)
  refine hu.trans ((logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by unfold inflated; positivity) he).trans_eq ?_)
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by norm_num),logb_pow]
  norm_num

theorem square_log {n : ℕ} (hn : 0 < n) :
    logb 2 ((n^2:ℕ):ℝ) ≤ 2*n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  have hh := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hp hn'
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hh
  rw [Nat.cast_pow,logb_pow]
  push_cast
  linarith only [hh]

theorem GridGain.complete (h : GridGain B V) : GapComplete B V := by
  intro c hc hcg
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max (M:ℝ) ((|logb 2 116160| + 30 + 4*c)/(gamma B-c)))
  have hnM : M < n := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn' : 0 < n := by omega
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn₂ : M ≤ n^2 := hnM.le.trans (by nlinarith)
  obtain ⟨m,K,u,hm,hK,hu,hv,hs,ha⟩ := hM (n^2) hn₂
  refine ⟨m,K,4*n^2,n^2+2*n+2,u,1/16,hK,by positivity,by positivity,hu,
    by norm_num,?_,hv,hs,?_⟩
  · rw [hm,pow_add,pow_add,Nat.mul_assoc (2^(n^2)) (2^(2*n)) (2^2)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_comm 2 n,pow_mul]
    exact (show 4*n^2 = n^2*2^2 by ring).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show n < 2^n from Nat.lt_two_pow_self).le 2))
  · have hh := grid_gain_log (by positivity) hK ha
    have hg := (div_lt_iff₀ (sub_pos.mpr hcg)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    have h₁ := mul_lt_mul_of_pos_right hg (zero_lt_one.trans_le hp)
    have h₂ : logb 2 116160 ≤ |logb 2 116160| * (n:ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hp)
    have h₃ := mul_le_mul_of_nonneg_left hp hc
    have h₄ := square_log hn'
    apply (lt_div_iff₀ (by positivity)).mpr
    push_cast at hh h₄ ⊢
    linarith only [hh,h₁,h₂,h₃,h₄]

#print axioms GridGain.complete
end
end KiwiLean.P5d
