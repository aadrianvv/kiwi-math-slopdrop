module

public import KiwiLean.P16a.DenseTail

/-! Rounding the requested number of primes in the dense range. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Asymptotics
open scoped Topology

private lemma dense_ratio_large :
    Tendsto (fun u : ℝ => u/log u) atTop atTop := by
  have hh : Tendsto (fun u : ℝ => log u/u) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero,?_⟩
    filter_upwards [eventually_gt_atTop 1] with u hu
    exact div_pos (log_pos hu) (zero_lt_one.trans hu)
  simpa only [Pi.inv_def,inv_div] using hh.inv_tendsto_nhdsGT_zero

/-- Fix the short side s before n grows. Choosing R just above
(1+3ε)M absorbs both s+1 and the length R/s of the other side. -/
theorem dense_sizes {t : ℕ → ℕ} (ht : ∀ᶠ n : ℕ in atTop, 1 ≤ t n ∧ t n ≤ n)
    (hj : (fun n : ℕ => log (log n)) =o[atTop] (fun n => log ((n:ℝ)/t n)))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      let U := log ((n:ℝ)/t n)
      let J := log (log n)
      let M := max (U/log (U/J)) (4*U/log U)
      0 < M ∧ ∃ R : ℕ, (1+2*ε)*4*U/log U ≤ (R:ℝ) ∧ (R:ℝ) ≤ 10*U ∧
        (1+ε)*U/log (U/J) + s + (R:ℝ)/s + 1 ≤ R ∧ (R:ℝ) ≤ (1+δ)*M := by
  let ε := min 1 δ / 4
  have he : 0 < ε := div_pos (lt_min zero_lt_one hd) (by norm_num)
  have he₁ : 4*ε ≤ 1 := by unfold ε; linarith only [min_le_left (1:ℝ) δ]
  have he₂ : 4*ε ≤ δ := by unfold ε; linarith only [min_le_right (1:ℝ) δ]
  obtain ⟨s,hs⟩ := exists_nat_gt (2/ε)
  have hs₁ : 2 ≤ (s:ℝ) := le_trans ((le_div_iff₀ he).mpr (by linarith)) hs.le
  have hs₂ : 0 < (s:ℝ) := by linarith
  refine ⟨s,by exact_mod_cast hs₁,ε,he,?_⟩
  obtain ⟨hu,hx⟩ := DenseTail.scales ht hj
  filter_upwards [hu.eventually_gt_atTop 0,(tendsto_log_atTop.comp hu).eventually_ge_atTop 1,
    (tendsto_log_atTop.comp hx).eventually_ge_atTop 1,
    (dense_ratio_large.comp hu).eventually_ge_atTop (((s:ℝ)+1)/ε)]
    with n hU hl hX hh U J M
  change 0 < U at hU
  change 1 ≤ log U at hl
  change 1 ≤ log (U/J) at hX
  change ((s:ℝ)+1)/ε ≤ U/log U at hh
  have hl' : 0 < log U := zero_lt_one.trans_le hl
  have h₁ : U/log (U/J) ≤ M := le_max_left _ _
  have h₂ : 4*U/log U ≤ M := le_max_right _ _
  have hM : 0 < M := (by positivity : 0 < 4*U/log U).trans_le h₂
  have hM' : M ≤ 4*U := max_le
    ((div_le_self hU.le hX).trans (by linarith)) (div_le_self (by positivity) hl)
  have ha : (s:ℝ)+1 ≤ ε*M := (div_le_iff₀' he).mp
    (hh.trans ((div_le_div_of_nonneg_right (by linarith) hl'.le).trans h₂))
  let R := ⌈(1+3*ε)*M⌉₊
  have hr : (1+3*ε)*M ≤ R := Nat.le_ceil _
  have hr' : (R:ℝ) < (1+3*ε)*M+1 := Nat.ceil_lt_add_one (by positivity)
  have hb : (R:ℝ) ≤ (1+4*ε)*M := by linarith only [hr',ha,hs₂]
  have hc : (R:ℝ) ≤ 2*M := by linarith only [hb,mul_le_mul_of_nonneg_right he₁ hM.le]
  have hd' : (R:ℝ)/s ≤ ε*M := by
    rw [div_le_iff₀ hs₂]
    linarith only [hc,mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hs).le hM.le]
  refine ⟨hM,R,?_,by linarith only [hc,hM',hU],?_,?_⟩
  · rw [mul_assoc, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans
      ((mul_le_mul_of_nonneg_right (by linarith) hM.le).trans hr)
  · rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+ε),ha,hd',hr]
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [he₂]) hM.le)

end KiwiLean.P16a
