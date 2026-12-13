module

public import KiwiLean.P16a.QuantileDiscard

/-! Exponential tails for prime-factor counts at the dense end. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real Asymptotics
open scoped Topology

namespace DenseTail

private lemma moment_tail {n t : ℕ} (ht : 0 < t) (hn : 0 < n)
    (P : Finset ℕ) {z b : ℝ} (hz : 1 < z)
    (hcost : log ((n:ℝ)/t) + log 10 + (z-1)*(∑ p ∈ P, (p:ℝ)⁻¹) ≤ b*log z) :
    (#{x ∈ Icc 1 n | b < ((x.primeFactors ∩ P).card:ℝ)}:ℝ) ≤ (t:ℝ)/10 := by
  apply (mul_le_mul_iff_left₀ (exp_pos (b*log z))).mp
  have he : (n:ℝ)*exp ((z-1)*(∑ p ∈ P, (p:ℝ)⁻¹)) ≤ t / 10 * exp (b*log z) := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_exp,log_exp]
    rw [log_div (by positivity) (by positivity)] at hcost
    linarith only [hcost]
  refine le_trans ?_ ((prime_factor_moment n P (sub_nonneg.mpr hz.le)).trans he)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x : ℕ => b < ((x.primeFactors ∩ P).card:ℝ)) (Icc 1 n))
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro x hx
  have h := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mem_filter.mp hx).2.le (log_pos hz).le)
  rw [exp_nat_mul,exp_log (zero_lt_one.trans hz)] at h
  rwa [add_sub_cancel]

/-- At scale X use the moment parameter X^a with a fixed a just below
one. Its cost absorbs a reciprocal sum of order (U/X) log X. -/
private theorem scale {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (n t : ℕ) (P : Finset ℕ) (U : ℝ),
      0 < t → 0 < n → U = log ((n:ℝ)/t) → 0 < U → 4*log 10/ε ≤ U →
      (∑ p ∈ P, (p:ℝ)⁻¹) ≤ 20*(U/X)*log X →
      (#{x ∈ Icc 1 n | (1+ε)*U/log X < ((x.primeFactors ∩ P).card:ℝ)}:ℝ) ≤ (t:ℝ)/10 := by
  let a := (1+ε/2)/(1+ε)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr ha')).bound
    (by positivity : 0 < ε/80)
  filter_upwards [hsmall,eventually_gt_atTop 1] with X hh hx n t P U ht hn he hu hl hp
  have hx' := zero_lt_one.trans hx
  have hlog := log_pos hx
  rw [norm_eq_abs,norm_eq_abs,abs_of_pos hlog,abs_of_pos (rpow_pos_of_pos hx' _)] at hh
  apply moment_tail ht hn P (one_lt_rpow hx ha)
  rw [← he,log_rpow hx']
  have hb : (1+ε)*U/log X * (a*log X) = (1+ε/2)*U := by
    unfold a
    field_simp
  have hs : (X^a-1) * (∑ p ∈ P, (p:ℝ)⁻¹) ≤ ε/4*U := by
    calc
      _ ≤ X^a * (20*(U/X)*log X) := mul_le_mul (by linarith) hp
        (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ ≤ X^a * (20*(U/X)*(ε/80 * X^(1-a))) := by gcongr
      _ = ε/4*U := by
        rw [rpow_sub hx',rpow_one]
        field_simp
        ring
  linarith only [hb,hs,(div_le_iff₀ hε).mp hl]

private theorem cutoff_sum {C : ℝ} (hc : 0 < C) :
    ∀ᶠ U : ℝ in atTop, (∑ p ∈ Nat.primesLE ⌊exp (C*U)⌋₊, (p:ℝ)⁻¹) ≤ 20*log U := by
  have ht := tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc))
  filter_upwards [ht.eventually eventually_prime_inverse_sum, ht.eventually_gt_atTop 1,
    eventually_ge_atTop C] with U hs hu hU
  have hU₀ := hc.trans_le hU
  have hu' : (1:ℝ) < ⌊exp (C*U)⌋₊ := by
    exact_mod_cast (show 1 < ⌊exp (C*U)⌋₊ from hu)
  have hl := log_le_log (zero_lt_one.trans hu') (Nat.floor_le (exp_pos (C*U)).le)
  rw [log_exp] at hl
  have hj := log_le_log (log_pos hu') hl
  rw [log_mul hc.ne' hU₀.ne'] at hj
  exact hs.trans (by dsimp only [Function.comp_apply,id_eq]; linarith only [hj,log_le_log hc hU])

theorem scales {t : ℕ → ℕ}
    (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n))) :
    Tendsto (fun n : ℕ => log ((n:ℝ)/t n)) atTop atTop ∧
    Tendsto (fun n : ℕ => log ((n:ℝ)/t n) / log (log n)) atTop atTop := by
  have hj : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hl : ∀ᶠ n : ℕ in atTop, log (log n) ≤ log ((n:ℝ)/t n) := by
    filter_upwards [ht,hu.bound zero_lt_one] with n ht' h
    have hh := log_nonneg ((one_le_div (Nat.cast_pos.mpr ht'.1 : (0:ℝ) < t n)).mpr
      (Nat.cast_le.mpr ht'.2))
    rw [norm_eq_abs,norm_eq_abs,abs_of_nonneg hh,one_mul] at h
    exact (le_abs_self _).trans h
  have hU := tendsto_atTop_mono' atTop hl hj
  refine ⟨hU,?_⟩
  have hh : Tendsto (fun n : ℕ => log (log n) / log ((n:ℝ)/t n)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu.tendsto_div_nhds_zero,?_⟩
    filter_upwards [hj.eventually_gt_atTop 0,hU.eventually_gt_atTop 0] with n h₁ h₂
    exact div_pos h₁ h₂
  simpa only [Pi.inv_def,inv_div] using hh.inv_tendsto_nhdsGT_zero

private lemma filter_cutoff (x : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    x.primeFactors ∩ Nat.primesLE ⌊y⌋₊ = x.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ y) := by
  ext p
  rw [mem_inter,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hy]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,Nat.prime_of_mem_primeFactors h.1⟩⟩

end DenseTail

/-- Both exceptional sets are small in comparison with the excess.
The second estimate counts only prime factors below the moving cutoff. -/
theorem dense_tail {t : ℕ → ℕ} {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hu : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n))) :
    ∀ᶠ n : ℕ in atTop,
      let U := log ((n:ℝ)/t n)
      let J := log (log n)
      (#{x ∈ Icc 1 n | (1+ε)*U/log (U/J) < (x.primeFactors.card:ℝ)} : ℝ) ≤ (t n:ℝ)/10 ∧
      (#{x ∈ Icc 1 n | (1+ε)*U/log U <
        ((x.primeFactors.filter (fun p:ℕ => (p:ℝ) ≤ exp (C*U))).card:ℝ)} : ℝ) ≤ (t n:ℝ)/10 := by
  obtain ⟨hU,hX⟩ := DenseTail.scales ht hu
  have hJ := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht,hU.eventually (DenseTail.scale hε),hX.eventually (DenseTail.scale hε),
    hU.eventually (DenseTail.cutoff_sum hC),eventually_prime_inverse_sum,
    hU.eventually_ge_atTop (4*log 10/ε), hU.eventually_gt_atTop 0,
    hJ.eventually_gt_atTop 0, (tendsto_log_atTop.comp hX).eventually_ge_atTop 1]
      with n htn hs hl hc hp ha h₁ h₂ h₃ U J
  have hn : 0 < n := htn.1.trans htn.2
  change 0 < U at h₁
  change 0 < J at h₂
  change 1 ≤ log (U/J) at h₃
  constructor
  · have hh : (∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹) ≤ 20 * (U / (U/J)) * log (U/J) := by
      rw [div_div_cancel₀ h₁.ne']
      exact hp.trans (by linarith only [mul_le_mul_of_nonneg_left h₃ h₂.le,h₂])
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
      (hl n (t n) (Nat.primesLE n) U htn.1 hn rfl h₁ ha hh)
    intro x hx
    obtain ⟨hxn,hx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxn,by rw [inter_eq_left.mpr (primeFactors_subset Subset.rfl hxn)]; exact hx⟩
  have hh : (∑ p ∈ Nat.primesLE ⌊exp (C*U)⌋₊, (p:ℝ)⁻¹) ≤ 20*(U/U)*log U := by
    rw [div_self h₁.ne',mul_one]
    exact hc
  have hf := hs n (t n) _ U htn.1 hn rfl h₁ ha hh
  simp_rw [DenseTail.filter_cutoff _ (exp_pos (C*U)).le] at hf
  exact hf

end KiwiLean.P16a
