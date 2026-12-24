module

public import KiwiLean.P16a.DenseTail

/-! Prime-factor tails uniform in the cofactor range and the real threshold. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real Asymptotics

namespace TransitionTail

private lemma moment {n M : ℕ} (hm : M ≤ n) {z b : ℝ} (hz : 1 < z)
    {A : Finset ℕ} (ha : A ⊆ Icc 1 M) (hw : ∀ x ∈ A, b ≤ (x.primeFactors.card:ℝ)) :
    (A.card:ℝ) ≤ M * exp ((z-1)*(∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) - b*log z) := by
  rw [exp_sub, ← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  refine le_trans ?_ (prime_factor_moment M (Nat.primesLE n) (sub_nonneg.mpr hz.le))
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro x hx
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hw x hx) (log_pos hz).le)
  rw [exp_nat_mul,exp_log (zero_lt_one.trans hz)] at he
  rw [inter_eq_left.mpr ((primeFactors_subset Subset.rfl (ha hx)).trans
    (Nat.primesLE_mono hm)),add_sub_cancel]
  exact he

private lemma cost {U J H a ε B w : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hJ : 1 ≤ J) (hl : 1 ≤ log U) (ha : a ≤ 1/8) (ha' : 8*a ≤ ε)
    (hsmall : log J ≤ a*log U) (hlog : log (log U) ≤ a*log U)
    (hlarge : 40/ε ≤ log U) (hB : 0 ≤ B) (hB' : B * log U ≤ ε/4*U)
    (hh : H ≤ 10*J) (hw : 0 ≤ w) (hw' : w ≤ 2*(U/log U)) :
    let z := U/(J*log U)
    1 < z ∧ (z-1)*H - (w-B)*log z ≤ -(w/(U/log U)-ε)*U := by
  intro z
  have hp := zero_lt_one.trans_le hl
  have hj := zero_lt_one.trans_le hJ
  have he : log z = log U - (log J + log (log U)) := by
    rw [show z = U/(J*log U) by rfl,log_div hU.ne' (by positivity),log_mul hj.ne' hp.ne']
  have hz : 1 < z := by
    apply (log_lt_log_iff zero_lt_one (show 0 < z by unfold z; positivity)).mp
    rw [log_one,he]
    linarith only [hsmall,hlog,mul_le_mul_of_nonneg_right ha hp.le,hp]
  refine ⟨hz,?_⟩
  have hm : (z-1)*H ≤ ε/4*U := by
    calc
      _ ≤ z*(10*J) := (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hz.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 10/log U * U := by unfold z; field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hU.le
        rw [div_le_iff₀ hp]
        linarith only [(div_le_iff₀ hε).mp hlarge]
  have hw₁ : w*log U ≤ 2*U := (le_div_iff₀ hp).mp (by rwa [mul_div_assoc])
  have hw₂ : w * (log J + log (log U)) ≤ ε/2*U := by
    have hc : log J + log (log U) ≤ ε/4 * log U := by
      linarith only [hsmall,hlog,mul_le_mul_of_nonneg_right ha' hp.le]
    linarith only [mul_le_mul_of_nonneg_left hc hw,mul_le_mul_of_nonneg_left hw₁ hε.le]
  have hb : B*log z ≤ ε/4*U := (mul_le_mul_of_nonneg_left
    (by linarith only [he,log_nonneg hJ,log_nonneg hl]) hB).trans hB'
  rw [show -(w/(U/log U)-ε)*U = ε*U-w*log U by field_simp; ring]
  linarith only [hm,hw₂,hb,congrArg (w * ·) he]

end TransitionTail

variable {t : ℕ → ℕ}
    (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    (hlog : (fun n : ℕ => log (log (log n))) =o[atTop] (fun n => log (log ((n:ℝ)/t n))))
    {ε : ℝ} (hε : 0 < ε)
include ht hj hlog hε

/-- The parameter U/(J log U) costs O(U/log U) in the moment bound
and has logarithm asymptotic to log U. This holds uniformly in M and
in every threshold w between zero and twice the transition scale. -/
theorem transition_tail_real (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      let h := U/log U
      ∀ (M : ℕ) (w : ℝ), M ≤ n → 0 ≤ w → w ≤ 2*h →
        ∀ A ⊆ Icc 1 M, (∀ x ∈ A, w-B ≤ (x.primeFactors.card:ℝ)) →
          (A.card:ℝ) ≤ M * exp (-(w/h-ε)*U) := by
  let a := min 1 ε / 8
  have ha : 0 < a := div_pos (lt_min zero_lt_one hε) (by norm_num)
  have ha₁ : a ≤ 1/8 := by unfold a; linarith only [min_le_left (1:ℝ) ε]
  have ha₂ : 8*a ≤ ε := by unfold a; linarith only [min_le_right (1:ℝ) ε]
  have hu := (DenseTail.scales ht hj).1
  have hl := tendsto_log_atTop.comp hu
  have hJ := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := (isLittleO_log_id_atTop.const_mul_left (B:ℝ)).bound
    (by positivity : 0 < ε/4)
  filter_upwards [eventually_prime_inverse_sum,hlog.bound ha,
    hl.eventually (isLittleO_log_id_atTop.bound ha), hu.eventually hb,
    hJ.eventually_ge_atTop 1,hu.eventually_gt_atTop 0,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (40/ε)] with n hsum hs hl' hb' hJ' hu' hp hh U h M w hm hw hw' A hA hω
  change 0 < U at hu'
  change 1 ≤ log U at hp
  have hp' := zero_lt_one.trans_le hp
  change ‖log (log (log n))‖ ≤ a * ‖log U‖ at hs
  change ‖log (log U)‖ ≤ a * ‖log U‖ at hl'
  change ‖(B:ℝ) * log U‖ ≤ ε/4*‖U‖ at hb'
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hp'] at hs hl'
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hu'] at hb'
  obtain ⟨hz,hc⟩ := TransitionTail.cost hε hu' hJ' hp ha₁ ha₂
    ((le_abs_self _).trans hs) ((le_abs_self _).trans hl') hh (Nat.cast_nonneg B)
    ((le_abs_self _).trans hb') hsum hw hw'
  exact (TransitionTail.moment hm hz hA hω).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hc) (Nat.cast_nonneg M))

theorem transition_tail (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      let h := U/log U
      ∀ M r : ℕ, M ≤ n → (r:ℝ) ≤ 2*h →
        (#{x ∈ Icc 1 M | r-B ≤ x.primeFactors.card}:ℝ) ≤ (M:ℝ)*exp (-((r:ℝ)/h-ε)*U) := by
  filter_upwards [transition_tail_real ht hj hlog hε B] with n hh U h M r hm hr
  apply hh M r hm (Nat.cast_nonneg _) hr _ (filter_subset _ _)
  intro x hx
  rw [sub_le_iff_le_add]
  exact_mod_cast (Nat.sub_le_iff_le_add.mp (mem_filter.mp hx).2)

/-- Removing all integers above the transition scale by a fixed relative
margin costs at most one tenth of the excess. -/
theorem transition_discard :
    ∀ᶠ n : ℕ in atTop, let U := log ((n:ℝ)/t n)
      let h := U/log U
      (#{x ∈ Icc 1 n | (1+ε)*h < (x.primeFactors.card:ℝ)}:ℝ) ≤ (t n:ℝ)/10 := by
  let d := min 1 ε / 2
  have hd : 0 < d := div_pos (lt_min zero_lt_one hε) (by norm_num)
  have hd₁ : 2*d ≤ 1 := by unfold d; linarith only [min_le_left (1:ℝ) ε]
  have hd₂ : 2*d ≤ ε := by unfold d; linarith only [min_le_right (1:ℝ) ε]
  have hu := (DenseTail.scales ht hj).1
  filter_upwards [ht, transition_tail_real ht hj hlog hd 0, hu.eventually_gt_atTop 1,
    hu.eventually_ge_atTop (log 10/d)] with n ht' hh hp hl U h
  change 1 < U at hp
  change log 10/d ≤ U at hl
  have h₀ : 0 < h := div_pos (zero_lt_one.trans hp) (log_pos hp)
  have ht₀ : (0:ℝ) < t n := Nat.cast_pos.mpr ht'.1
  have hn := ht₀.trans_le (Nat.cast_le.mpr ht'.2)
  refine le_trans (hh n ((1+2*d)*h) le_rfl (by positivity)
    (mul_le_mul_of_nonneg_right (by linarith) h₀.le) _ (filter_subset _ _) ?_) ?_
  · intro x hx
    rw [Nat.cast_zero,sub_zero]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hd₂]) h₀.le).trans
      (mem_filter.mp hx).2.le
  rw [mul_div_cancel_right₀ _ h₀.ne',← log_le_log_iff (by positivity) (by positivity),
    log_mul hn.ne' (by positivity),log_exp,log_div ht₀.ne' (by norm_num)]
  have he : U = log n - log (t n) := log_div hn.ne' ht₀.ne'
  linarith only [he,(div_le_iff₀ hd).mp hl]

end KiwiLean.P16a
