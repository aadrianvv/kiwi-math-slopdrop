import KiwiLean.P5d.GapCertificate

/-! A single amplified exponent needs good strict mesh certificates
only up to that exponent, not all the way up to the Brownian optimal
one. Dyadic exponents are sampled at squares to absorb block overhead. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory KiwiLean.P5d Filter Real
noncomputable section

private theorem reserve_decay :
    ∀ᶠ m : ℕ in atTop, (2:ℝ)^m*(3/4:ℝ)^(4*m) < 1/128 := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (2:ℝ)*(3/4)^4 < 1)
  filter_upwards [he.eventually_lt_const (by norm_num : (0:ℝ)<1/128)] with m h
  rwa [pow_mul,← mul_pow]

theorem direct_certificate {B : ProbabilityMeasure (WalkPath 2)} {c r : ℝ}
    (hc : 0 ≤ c) (hr : c < r)
    (h : ∀ᶠ N : ℕ in atTop, (∃ m : ℕ, N = 2^m) → ∃ (K : ℕ) (u : ℝ),
      0 < K ∧ 0 < u ∧ 2*(2:ℝ) ≤ (((N-1:ℕ):ℝ)+1)*u^2 ∧
      3/128 ≤ gapSurplus B (N-1) K u ∧ (N:ℝ)^r < 1/128*K/2) :
    Certified B 2 c := by
  have ht : Tendsto (fun n : ℕ ↦ n^2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) n) tendsto_id
  have hu : Tendsto (fun n : ℕ ↦ (2:ℕ)^(n^2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp ht
  obtain ⟨n,hn,hN,hp,ho⟩ := ((hu.eventually h).and ((ht.eventually reserve_decay).and
    ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (4*c/(r-c))))))).exists
  let N := (2:ℕ)^(n^2)
  obtain ⟨K,u,hK,h₁,h₂,h₃,h₄⟩ := hn ⟨n^2,rfl⟩
  have he : N-1+1 = N := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have he' : ((N-1:ℕ):ℝ)+1 = (2:ℝ)^(n^2) := by
    exact_mod_cast he
  refine ⟨N-1,K,4*n^2,n^2+2*n+2,u,1/128,hK,by positivity,by positivity,h₁,
    by norm_num,?_,h₂,?_,?_⟩
  · rw [he,show N = 2^(n^2) from rfl,pow_add,pow_add,Nat.mul_assoc (2^(n^2)) (2^(2*n)) (2^2)]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_comm 2 n,pow_mul]
    exact (show 4*n^2 = n^2*2^2 by ring).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show n < 2^n from Nat.lt_two_pow_self).le 2))
  · refine lt_of_lt_of_le ?_ h₃
    rw [he']
    change (2:ℝ)^(n^2) * (3/4:ℝ)^(4*n^2) < 1/128 at hN
    linarith only [hN]
  · change (↑(2^(n^2):ℕ):ℝ)^r < 1/128*(K:ℝ)/2 at h₄
    have hh := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity) h₄
    rw [logb_rpow_eq_mul_logb_of_pos (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      logb_pow,logb_self_eq_one (by norm_num),mul_one] at hh
    have hg := (div_lt_iff₀ (sub_pos.mpr hr)).mp ho
    have hp' : (1:ℝ) ≤ n := by exact_mod_cast hp
    have ha := mul_lt_mul_of_pos_right hg (zero_lt_one.trans_le hp')
    have hb := mul_le_mul_of_nonneg_left hp' hc
    apply (lt_div_iff₀ (by positivity)).mpr
    push_cast at hh ⊢
    linarith only [hh,ha,hb]

#print axioms direct_certificate
end
end KiwiLean.P5e.Bonus
