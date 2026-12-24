module

public import KiwiLean.P16a.TiltedMeanBins

/-! Uniform first moment bound for the tilted prime weights. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real Finset

/-- A penalty of at least four logarithms absorbs the full reciprocal sum. -/
private theorem suppressed_sum {L d : ℝ} {n r : ℕ} (hd : 1 ≤ d)
    (hh : ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 20 * d)
    (S : Finset ℕ) (hs : S ⊆ Nat.primesLE n)
    (hc : ∀ p ∈ S, 4*log d ≤ penalty L d r + |log p-L/r|/(16*r)) :
    ∑ p ∈ S, weight L d r p ≤ 20 * exp (d+10000) / d := by
  have hd' : 0 < d := by linarith
  have hsum : ∑ p ∈ S, (p:ℝ)⁻¹ ≤ 20*d := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs ?_) hh
    exact fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p)
  calc
    _ ≤ exp (d+10000 - 4*log d) * (∑ p ∈ S, (p:ℝ)⁻¹) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      unfold weight
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hc p hp]))
        (inv_nonneg.mpr (Nat.cast_nonneg p))
    _ ≤ exp (d+10000 - 4*log d) * (20*d) :=
      mul_le_mul_of_nonneg_left hsum (exp_pos _).le
    _ ≤ _ := by
      rw [exp_sub,show 4*log d = log (d^4) by rw [log_pow]; norm_num,exp_log (by positivity)]
      have h := one_le_pow₀ hd (n := 2)
      field_simp
      nlinarith

private theorem mean_le {L d : ℝ} {n r : ℕ} (hd : 1 ≤ d) (hr : 3 ≤ r)
    (hlog : 4*log d ≤ d/32000)
    (hh : ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 20 * d) :
    ∑ p ∈ Nat.primesLE n, weight L d r p ≤ 10^10 * exp (d+10000) / d := by
  have hd' : 0 < d := by linarith
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hrp : 0 < (r:ℝ) := by linarith
  by_cases h : L/r ≥ r*d/1000
  · have hm : 0 < L/r := lt_of_lt_of_le (by positivity) h
    let S := (Nat.primesLE n).filter fun p : ℕ => ¬log p < L/r/2
    have hs (p) (hp : p ∈ S) : Nat.Prime p ∧ L/r/2 ≤ log p := by
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primesLE hp, le_of_not_gt hp'⟩
    rw [← sum_filter_add_sum_filter_not (Nat.primesLE n) (fun p : ℕ => log p < L/r/2)]
    have hsmall : ∑ p ∈ (Nat.primesLE n).filter (fun p : ℕ => log p < L/r/2),
        weight L d r p ≤ 20 * exp (d+10000) / d := by
      refine suppressed_sum hd hh _ (filter_subset _ _) fun p hp => ?_
      rw [penalty,ite_eq_left h,zero_add]
      refine hlog.trans ((le_div_iff₀ (by positivity : 0 < 16*(r:ℝ))).mpr ?_)
      exact le_trans (by linarith only [h,(mem_filter.mp hp).2]) (neg_le_abs (log p - L/r))
    have hlarge : ∑ p ∈ S, weight L d r p ≤ exp (d+10000) * (17*r*(36/(L/r))) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (localized_sum hm hr' S hs) (exp_pos _).le)
      rw [mul_sum]
      refine le_of_eq (sum_congr rfl fun p _ => ?_)
      rw [weight,penalty,ite_eq_left h,sub_zero,sub_eq_add_neg,exp_add,div_eq_mul_inv,mul_assoc]
    refine (add_le_add hsmall hlarge).trans ?_
    have hbound : 17*r*(36/(L/r)) ≤ 612000/d := by
      rw [← mul_div_assoc,div_le_div_iff₀ hm hd']
      linarith only [h]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound (exp_pos _).le)).trans ?_
    field_simp
    norm_num
  · refine (suppressed_sum hd hh _ Subset.rfl (L := L) (r := r) ?_).trans ?_
    · intro p _
      rw [penalty,ite_eq_right h]
      exact le_add_of_nonneg_right (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (exp_pos _).le) hd'.le

/-- The weighted prime sum and the size of the prime reservoir below
exp(w) have the same uniform upper bound, independently of the reference V. -/
theorem tilted_mean_at :
    ∀ᶠ n : ℕ in atTop, ∀ (d V : ℝ) (r : ℕ),
      let L := log n
      let J := log L
      let w := d+10000
      J/2 ≤ d → d ≤ L → 3 ≤ r →
        (∑ p ∈ Nat.primesLE n, weight V d r p) ≤ 10^10 * exp w / d ∧
        (Nat.primeCounting ⌊exp w⌋₊:ℝ) ≤ 10^10 * exp w / d := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/128000))
  obtain ⟨b,hb⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_prime_inverse_sum, ht.eventually_ge_atTop (2*max 1 (max a b))]
    with n hh hj d V r
  change 2*max 1 (max a b) ≤ log (log n) at hj
  dsimp only
  intro hd _ hr
  have h : max 1 (max a b) ≤ d := by linarith
  obtain ⟨hd',h'⟩ := max_le_iff.mp h
  obtain ⟨ha',hb'⟩ := max_le_iff.mp h'
  have hdpos : 0 < d := by linarith
  constructor
  · refine mean_le hd' hr ?_ (hh.trans (by linarith))
    have hlog := ha d ha'
    rw [id_eq,norm_of_nonneg hdpos.le,norm_of_nonneg (log_nonneg hd')] at hlog
    linarith
  · have hc := hb (d+10000) (by linarith)
    rw [log_exp] at hc
    exact hc.trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
        (exp_pos _).le)
      hdpos (by linarith))

/-- The weighted prime sum and the size of the prime reservoir below
exp(w) have the same uniform upper bound. -/
theorem tilted_mean :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℝ) (r : ℕ),
      let L := log n
      let J := log L
      let w := d+10000
      J/2 ≤ d → d ≤ L → 3 ≤ r →
        (∑ p ∈ Nat.primesLE n, weight L d r p) ≤ 10^10 * exp w / d ∧
        (Nat.primeCounting ⌊exp w⌋₊:ℝ) ≤ 10^10 * exp w / d := by
  filter_upwards [tilted_mean_at] with n h d r
  exact h d (log n) r

end KiwiLean.P16a.Tilted
